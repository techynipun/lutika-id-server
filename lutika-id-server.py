#!/usr/bin/env python3
"""Lutika ID server - Lutika username + real contact email OTP verification + AES-256-GCM encrypted sync."""
import os, re, json, time, hmac, uuid, sqlite3, hashlib, secrets, smtplib, subprocess, threading
import base64, urllib.request, urllib.error
from urllib.parse import urlparse, parse_qs, urlencode
from email.message import EmailMessage
from http.server import ThreadingHTTPServer, BaseHTTPRequestHandler

try:
    from cryptography.hazmat.primitives.ciphers.aead import AESGCM
except ImportError:
    AESGCM = None

HOST = os.environ.get("LUTIKA_ID_HOST", "0.0.0.0")
PORT = int(os.environ.get("LUTIKA_ID_PORT", os.environ.get("PORT", "8787")))
DOMAIN = os.environ.get("LUTIKA_DOMAIN", "lutika-id.duckdns.org").strip().lower()
RESERVED = {"admin", "root", "support", "system", "lutika", "aurora", "api", "mail", "www", "store"}

def db_path():
    if os.environ.get("LUTIKA_ID_DB"):
        p = os.path.abspath(os.environ["LUTIKA_ID_DB"])
        os.makedirs(os.path.dirname(p), exist_ok=True)
        return p
    if os.path.isdir("/data") and os.access("/data", os.W_OK):
        return "/data/lutika-id.sqlite3"
    d = "/var/lib/lutika-id" if os.access("/var/lib/lutika-id", os.W_OK) else os.path.expanduser("~/.local/share/lutika-id")
    os.makedirs(d, exist_ok=True)
    return d + "/lutika-id.sqlite3"

DBP = db_path()
db = sqlite3.connect(DBP, check_same_thread=False)
db.row_factory = sqlite3.Row
db.executescript("""
CREATE TABLE IF NOT EXISTS users(
    id TEXT PRIMARY KEY, email TEXT UNIQUE, name TEXT, salt BLOB, pw BLOB,
    verified INTEGER DEFAULT 0, avatar BLOB, created REAL, phone TEXT, contact_email TEXT
);
CREATE TABLE IF NOT EXISTS tokens(h TEXT PRIMARY KEY, uid TEXT, exp REAL);
CREATE TABLE IF NOT EXISTS codes(email TEXT, kind TEXT, code TEXT, exp REAL, tries INTEGER DEFAULT 0, PRIMARY KEY(email, kind));
CREATE TABLE IF NOT EXISTS attempts(email TEXT, t REAL);
CREATE TABLE IF NOT EXISTS devices(id TEXT PRIMARY KEY, uid TEXT, name TEXT, seen REAL);
CREATE TABLE IF NOT EXISTS notes(id INTEGER PRIMARY KEY AUTOINCREMENT, uid TEXT, title TEXT, body TEXT, t REAL);
CREATE TABLE IF NOT EXISTS ai_usage(uid TEXT, day TEXT, n INTEGER, PRIMARY KEY(uid, day));
CREATE TABLE IF NOT EXISTS sms_log(day TEXT PRIMARY KEY, n INTEGER);
CREATE TABLE IF NOT EXISTS sync(uid TEXT, ns TEXT, data TEXT, ver INTEGER, t REAL, PRIMARY KEY(uid, ns));
""")
lock = threading.Lock()
for col_sql in ("ALTER TABLE users ADD COLUMN phone TEXT",
                "ALTER TABLE users ADD COLUMN contact_email TEXT"):
    try:
        db.execute(col_sql); db.commit()
    except sqlite3.OperationalError:
        pass

# ---------------- AES-256-GCM Encryption ----------------
def load_sync_key():
    env = os.environ.get("LUTIKA_SYNC_KEY", "").strip()
    if env:
        try:
            raw = base64.b64decode(env)
            if len(raw) == 32:
                return raw
        except Exception:
            pass
    key_file = os.path.join(os.path.dirname(DBP), "sync.key")
    if os.path.exists(key_file):
        try:
            return base64.b64decode(open(key_file, "r").read().strip())
        except Exception:
            pass
    raw = os.urandom(32)
    try:
        with open(key_file, "w") as f:
            f.write(base64.b64encode(raw).decode())
    except OSError:
        pass
    return raw

SYNC_KEY = load_sync_key()

def encrypt_sync(plaintext: str) -> str:
    if AESGCM is None:
        return plaintext
    nonce = os.urandom(12)
    ct = AESGCM(SYNC_KEY).encrypt(nonce, plaintext.encode("utf-8"), None)
    return "enc:v1:" + base64.b64encode(nonce + ct).decode()

def decrypt_sync(stored: str) -> str:
    if not stored or not stored.startswith("enc:v1:"):
        return stored
    if AESGCM is None:
        return stored
    try:
        raw = base64.b64decode(stored[7:])
        return AESGCM(SYNC_KEY).decrypt(raw[:12], raw[12:], None).decode("utf-8")
    except Exception:
        return ""

class Err(Exception):
    def __init__(s, status, msg): s.status, s.msg = status, msg

def q(sql, *a):
    with lock:
        cur = db.execute(sql, a); db.commit(); return cur

def hashpw(pw, salt):
    return hashlib.scrypt(pw.encode(), salt=salt, n=2 ** 14, r=8, p=1, dklen=32)

def profile(u):
    return {"id": u["id"], "email": u["email"], "name": u["name"]}

def issue(uid):
    q("DELETE FROM tokens WHERE exp<?", time.time())
    t = secrets.token_urlsafe(32)
    q("INSERT INTO tokens VALUES(?,?,?)", hashlib.sha256(t.encode()).hexdigest(), uid, time.time() + 90 * 86400)
    return t

def device_of(b):
    d = b.get("device") or {}
    return str(d.get("id", ""))[:64], str(d.get("name", "Unknown device"))[:60]

def reg_device(uid, did, name):
    if did:
        q("REPLACE INTO devices VALUES(?,?,?,?)", did, uid, name, time.time())

def sms_provider():
    p = os.environ.get("LUTIKA_SMS_PROVIDER", "").lower()
    return p if p in ("twilio", "webhook", "console") else ""

def sms_countries():
    return [c.strip() for c in os.environ.get("LUTIKA_SMS_COUNTRIES", "+91").split(",") if c.strip()]

def require_phone():
    return os.environ.get("LUTIKA_REQUIRE_PHONE", "1" if sms_provider() else "0") == "1"

def mask(p):
    return p[:3] + " ••••• ••" + p[-3:]

def need_phone(b, required):
    p = re.sub(r"[ \-().]", "", str(b.get("phone", "") or ""))
    if not p:
        if required: raise Err(400, "Enter your mobile number with country code, e.g. +91 98765 43210.")
        return None
    if not re.fullmatch(r"\+[1-9]\d{7,14}", p):
        raise Err(400, "Enter your mobile number with country code, e.g. +91 98765 43210.")
    if sms_provider() and not any(p.startswith(c) for c in sms_countries()):
        raise Err(400, "Text messages are only available for " + ", ".join(sms_countries()) + ".")
    return p

def _post(url, data, headers):
    if not (url.startswith("https://") or re.match(r"^http://(127\.0\.0\.1|localhost)(:|/)", url)):
        raise ValueError("https only")
    with urllib.request.urlopen(urllib.request.Request(url, data=data, headers=headers, method="POST"), timeout=15) as r:
        r.read()

def send_sms(to, text, code, kind):
    prov = sms_provider(); day = time.strftime("%Y-%m-%d", time.gmtime())
    throttle("sms:" + to, 3)
    row = q("SELECT n FROM sms_log WHERE day=?", day).fetchone()
    if (row["n"] if row else 0) >= int(os.environ.get("LUTIKA_SMS_DAILY_CAP", "300")):
        raise Err(503, "Text messages are paused for today.")
    try:
        if prov == "console":
            print(f"[dev-sms] to {to}: {text}", flush=True)
        elif prov == "twilio":
            base = os.environ.get("LUTIKA_TWILIO_BASE", "https://api.twilio.com")
            sid, tok = os.environ["LUTIKA_TWILIO_SID"], os.environ["LUTIKA_TWILIO_TOKEN"]
            f = {"To": to, "Body": text}
            svc = os.environ.get("LUTIKA_TWILIO_MSG_SERVICE")
            f["MessagingServiceSid" if svc else "From"] = svc or os.environ["LUTIKA_TWILIO_FROM"]
            _post(f"{base}/2010-04-01/Accounts/{sid}/Messages.json", urlencode(f).encode(),
                  {"Authorization": "Basic " + base64.b64encode(f"{sid}:{tok}".encode()).decode(),
                   "Content-Type": "application/x-www-form-urlencoded"})
        else:
            h = {"Content-Type": "application/json"}
            if os.environ.get("LUTIKA_SMS_WEBHOOK_KEY"):
                h["Authorization"] = "Bearer " + os.environ["LUTIKA_SMS_WEBHOOK_KEY"]
            _post(os.environ["LUTIKA_SMS_WEBHOOK_URL"],
                  json.dumps({"to": to, "text": text, "code": code, "kind": kind}).encode(), h)
    except Exception:
        raise Err(502, "I couldn't send the text message.")
    q("INSERT INTO sms_log VALUES(?,1) ON CONFLICT(day) DO UPDATE SET n=n+1", day)

def send_code(email, kind, info=""):
    """Sends OTP via Brevo HTTPS API (or SMS if configured)."""
    code = f"{secrets.randbelow(10 ** 6):06d}"
    q("REPLACE INTO codes VALUES(?,?,?,?,0)", email, kind, code, time.time() + 900)
    text = {
        "verify": "Your Lutika ID verification code is {c}.",
        "reset": "Your Lutika ID password reset code is {c}.",
        "login": "Code {c} to approve a Lutika ID sign-in on {i}. If this wasn't you, change your password."
    }[kind].format(c=code, i=info or "a new device") + " It expires in 15 minutes."
    u = q("SELECT id, phone, contact_email FROM users WHERE email=?", email).fetchone()
    if u and kind != "verify" and q("SELECT 1 FROM devices WHERE uid=?", u["id"]).fetchone():
        q("INSERT INTO notes(uid,title,body,t) VALUES(?,?,?,?)", u["id"], "Lutika ID", text, time.time())
        q("DELETE FROM notes WHERE t<?", time.time() - 86400)
    if os.environ.get("LUTIKA_DEV_NOTIFY"):
        try: subprocess.Popen(["notify-send", "-a", "Lutika ID", "Lutika ID", text])
        except OSError: pass
    chan = os.environ.get("LUTIKA_OTP_CHANNEL", "sms" if sms_provider() else "email")
    sent, hint = "", ""
    if u and u["phone"] and sms_provider() and chan in ("sms", "both"):
        send_sms(u["phone"], text + " Don't share it with anyone.", code, kind)
        sent, hint = "sms", mask(u["phone"])
    if chan in ("email", "both") or not sent:
        target_email = (u["contact_email"] if u and u["contact_email"] else email)
        api_key = os.environ.get("BREVO_API_KEY", "").strip()
        if api_key:
            sender = os.environ.get("LUTIKA_SMTP_FROM", "Lutika ID <no-reply@lutika-id.duckdns.org>")
            # Parse "Name <email>" format if present
            m = re.match(r"^(.*)<([^>]+)>$", sender)
            sender_name = m.group(1).strip() if m else "Lutika ID"
            sender_email = m.group(2).strip() if m else sender.strip()
            payload = {
                "sender": {"name": sender_name or "Lutika ID", "email": sender_email},
                "to": [{"email": target_email}],
                "subject": "Your Lutika ID code",
                "textContent": text
            }
            req = urllib.request.Request(
                "https://api.brevo.com/v3/smtp/email",
                data=json.dumps(payload).encode(),
                method="POST",
                headers={"Content-Type": "application/json", "api-key": api_key, "Accept": "application/json"}
            )
            try:
                urllib.request.urlopen(req, timeout=15).read()
            except Exception as e:
                print(f"[brevo-api] error sending to {target_email}: {e}", flush=True)
                raise Err(502, "Could not send verification email.")
        else:
            host = os.environ.get("LUTIKA_SMTP_HOST")
            if not host:
                print(f"[dev] {kind} code for {target_email}: {code}", flush=True)
            else:
                m = EmailMessage()
                m["Subject"] = "Your Lutika ID code"
                m["From"] = os.environ.get("LUTIKA_SMTP_FROM", "Lutika ID <no-reply@localhost>")
                m["To"] = target_email
                m.set_content(text)
                with smtplib.SMTP(host, int(os.environ.get("LUTIKA_SMTP_PORT", "587"))) as sm:
                    sm.starttls()
                    if os.environ.get("LUTIKA_SMTP_USER"):
                        sm.login(os.environ["LUTIKA_SMTP_USER"], os.environ.get("LUTIKA_SMTP_PASS", ""))
                    sm.send_message(m)
        sent = sent or "email"
        hint = target_email if sent == "email" else hint
    return {"sent": sent, "hint": hint}
    
def check_code(email, kind, code):
    r = q("SELECT * FROM codes WHERE email=? AND kind=?", email, kind).fetchone()
    if not r or r["exp"] < time.time() or r["tries"] >= 5:
        raise Err(400, "That code is invalid or expired. Request a new one.")
    if not hmac.compare_digest(r["code"], str(code).strip()):
        q("UPDATE codes SET tries=tries+1 WHERE email=? AND kind=?", email, kind)
        raise Err(400, "Wrong code.")
    q("DELETE FROM codes WHERE email=? AND kind=?", email, kind)

def throttle(key, limit=8):
    q("DELETE FROM attempts WHERE t<?", time.time() - 900)
    if q("SELECT COUNT(*) c FROM attempts WHERE email=?", key).fetchone()["c"] >= limit:
        raise Err(429, "Too many attempts. Try again in 15 minutes.")
    q("INSERT INTO attempts VALUES(?,?)", key, time.time())

DUMMY = os.urandom(16)
USERNAME_RE = re.compile(r"^[a-z0-9][a-z0-9._]{2,31}$")

def normalize_email(val):
    s = str(val or "").strip().lower()
    if "@" not in s:
        s = f"{s}@{DOMAIN}"
    if not re.match(r"^[^@\s]+@[^@\s]+\.[^@\s]+$", s) or len(s) > 120:
        raise Err(400, "Enter a valid email address.")
    return s

def need_email(b):
    return normalize_email(b.get("email", ""))

def need_pw(b):
    p = str(b.get("password", ""))
    if len(p) < 8:
        raise Err(400, "Password must be at least 8 characters.")
    return p

# ---------------- AI assistant ----------------
AI_LIMIT = int(os.environ.get("LUTIKA_AI_DAILY", "60"))

def ai_providers():
    try: p = json.loads(os.environ.get("LUTIKA_AI_PROVIDERS", "[]"))
    except ValueError: return []
    return [x for x in p if isinstance(x, dict) and x.get("url") and x.get("model")] if isinstance(p, list) else []

PERSONA = """You are Aurora, the friendly built-in assistant of Lutika OS, a fast, privacy-respecting Linux desktop.
Personality: warm, curious and a little playful. Talk like a clever friend, not a manual. Keep replies short (1-4 sentences).
Reply with ONE JSON object: {"say": "<reply>", "actions": [{"name": "<action>", "args": {...}}]}."""

def ask_provider(p, messages):
    req = urllib.request.Request(
        p["url"].rstrip("/") + "/chat/completions", method="POST",
        data=json.dumps({"model": p["model"], "messages": messages, "temperature": 0.7, "max_tokens": 600}).encode(),
        headers={"Content-Type": "application/json", "Authorization": "Bearer " + str(p.get("key", ""))})
    with urllib.request.urlopen(req, timeout=25) as r:
        return str(json.loads(r.read())["choices"][0]["message"]["content"])

def parse_ai(content, names):
    c = re.sub(r"^```(?:json)?|```$", "", content.strip(), flags=re.M).strip()
    i, j = c.find("{"), c.rfind("}")
    try:
        d = json.loads(c[i:j + 1]); say = str(d.get("say", ""))[:1500]; acts = d.get("actions")
    except Exception:
        return {"say": content.strip()[:1500], "actions": []}
    out = [{"name": a["name"], "args": a.get("args", {})} for a in (acts if isinstance(acts, list) else [])[:8]
           if isinstance(a, dict) and a.get("name") in names and isinstance(a.get("args", {}), dict)]
    return {"say": say, "actions": out}

def ai_chat(uid, b):
    provs = ai_providers()
    if not provs:
        raise Err(503, "AI isn't set up on this server yet.")
    day = time.strftime("%Y-%m-%d", time.gmtime())
    row = q("SELECT n FROM ai_usage WHERE uid=? AND day=?", uid, day).fetchone()
    used = row["n"] if row else 0
    if used >= AI_LIMIT:
        raise Err(429, f"Used today's {AI_LIMIT} AI answers.")
    msgs = [{"role": m["role"], "content": str(m.get("content", ""))[:1500]} for m in (b.get("messages") or [])[-10:]
            if isinstance(m, dict) and m.get("role") in ("user", "assistant")]
    if not msgs or msgs[-1]["role"] != "user":
        raise Err(400, "Say something first.")
    spec = [x for x in (b.get("spec") or [])[:40] if isinstance(x, dict) and re.match(r"^[a-z_]{1,40}$", str(x.get("name", "")))]
    names = {x["name"] for x in spec}
    lines = [f"- {x['name']}: {str(x.get('desc', ''))[:200]}" for x in spec]
    system = PERSONA + f"\nCurrent time: {str(b.get('now', ''))[:40]}\nActions:\n" + "\n".join(lines)
    for p in provs:
        try:
            content = ask_provider(p, [{"role": "system", "content": system}] + msgs)
            break
        except Exception:
            continue
    else:
        raise Err(503, "The AI is busy right now.")
    q("INSERT INTO ai_usage VALUES(?,?,1) ON CONFLICT(uid,day) DO UPDATE SET n=n+1", uid, day)
    r = parse_ai(content, names); r["left"] = AI_LIMIT - used - 1
    return r

# ---------------- HTTP Handler ----------------
class H(BaseHTTPRequestHandler):
    def reply(s, status, body, ctype="application/json"):
        data = body if isinstance(body, bytes) else json.dumps(body).encode()
        s.send_response(status)
        s.send_header("Content-Type", ctype)
        s.send_header("X-Content-Type-Options", "nosniff")
        s.send_header("Cache-Control", "no-store")
        s.send_header("Content-Length", str(len(data)))
        s.end_headers()
        s.wfile.write(data)

    def user(s):
        t = (s.headers.get("Authorization") or "")[7:]
        r = q("SELECT u.* FROM tokens t JOIN users u ON u.id=t.uid WHERE t.h=? AND t.exp>?",
              hashlib.sha256(t.encode()).hexdigest(), time.time()).fetchone()
        if not r:
            raise Err(401, "Please sign in again.")
        return r

    timeout = 30

    def ip(s):
        if os.environ.get("LUTIKA_TRUST_PROXY") and s.headers.get("X-Forwarded-For"):
            return s.headers["X-Forwarded-For"].split(",")[-1].strip()
        return s.client_address[0]

    def raw(s, limit=1_200_000):
        try: n = int(s.headers.get("Content-Length") or 0)
        except ValueError: raise Err(400, "Bad request.")
        if n < 0: raise Err(400, "Bad request.")
        if n > limit: raise Err(413, "Too large.")
        return s.rfile.read(n)

    def run(s, fn):
        try:
            s.reply(200, fn())
        except Err as e:
            s.reply(e.status, {"error": e.msg})
        except Exception as e:
            print("error:", e, flush=True)
            s.reply(500, {"error": "Server error"})

    def do_GET(s):
        pu = urlparse(s.path); P = pu.path; qs = parse_qs(pu.query)
        def go():
            if P == "/health":
                return {"ok": True, "service": "lutika-id", "domain": DOMAIN, "time": int(time.time())}
            if P == "/check-username":
                throttle("chk:" + s.ip(), 30)
                name = (qs.get("name", [""])[0] or "").strip().lower()
                if name.startswith("@"):
                    name = name[1:]
                if not USERNAME_RE.match(name) or name in RESERVED:
                    return {"status": "invalid", "message": "3-32 chars: a-z, 0-9, dot, underscore"}
                full = f"{name}@{DOMAIN}"
                exists = q("SELECT 1 FROM users WHERE email=?", full).fetchone()
                if exists:
                    return {"status": "taken", "message": "Already taken"}
                return {"status": "available", "message": "Available"}
            if P == "/info":
                return {"domain": DOMAIN, "phone": "required" if require_phone() else ("optional" if sms_provider() else "off"),
                        "countries": sms_countries()}
            if P == "/me":
                return profile(s.user())
            if P == "/avatar":
                a = s.user()["avatar"]
                if not a: raise Err(404, "No picture.")
                return a
            u = s.user()
            if P == "/sync":
                return {r["ns"]: {"ver": r["ver"], "t": r["t"]} for r in q("SELECT ns,ver,t FROM sync WHERE uid=?", u["id"])}
            if P.startswith("/sync/"):
                r = q("SELECT * FROM sync WHERE uid=? AND ns=?", u["id"], P[6:]).fetchone()
                if not r: raise Err(404, "Nothing stored.")
                return {"ver": r["ver"], "t": r["t"], "data": decrypt_sync(r["data"])}
            if P == "/ai/usage":
                row = q("SELECT n FROM ai_usage WHERE uid=? AND day=?", u["id"], time.strftime("%Y-%m-%d", time.gmtime())).fetchone()
                return {"used": row["n"] if row else 0, "limit": AI_LIMIT, "available": bool(ai_providers())}
            if P == "/devices":
                return [{"id": r["id"], "name": r["name"], "seen": r["seen"]}
                        for r in q("SELECT * FROM devices WHERE uid=? ORDER BY seen DESC", u["id"])]
            if P == "/notifications":
                after = int(qs.get("after", ["-1"])[0])
                if after < 0:
                    return {"last": q("SELECT COALESCE(MAX(id),0) m FROM notes WHERE uid=?", u["id"]).fetchone()["m"], "notes": []}
                for _ in range(20):
                    rows = q("SELECT * FROM notes WHERE uid=? AND id>? ORDER BY id", u["id"], after).fetchall()
                    if rows:
                        return {"last": rows[-1]["id"], "notes": [{"title": r["title"], "body": r["body"]} for r in rows]}
                    time.sleep(1)
                return {"last": after, "notes": []}
            raise Err(404, "Not found")
        try:
            r = go()
            s.reply(200, r, "application/octet-stream" if isinstance(r, bytes) else "application/json")
        except Err as e:
            s.reply(e.status, {"error": e.msg})

    def do_POST(s):
        def go():
            p = s.path
            if p == "/avatar":
                a = s.raw(1_000_000)
                if not (a.startswith(b"\x89PNG\r\n\x1a\n") or a.startswith(b"\xff\xd8\xff")):
                    raise Err(400, "Pictures must be PNG or JPEG (max 1 MB).")
                q("UPDATE users SET avatar=? WHERE id=?", a, s.user()["id"])
                return {"ok": True}
            if p == "/logout":
                q("DELETE FROM tokens WHERE uid=?", s.user()["id"])
                return {"ok": True}
            try: b = json.loads(s.raw() or b"{}")
            except ValueError: raise Err(400, "Bad request.")
            if p == "/ai/chat":
                u = s.user(); throttle("ai:" + u["id"], 30)
                return ai_chat(u["id"], b)
            if p in ("/register", "/verify", "/login", "/login/confirm", "/reset", "/reset/confirm"):
                throttle("ip:" + s.ip(), 60)
            if p == "/register":
                e, pw = need_email(b), need_pw(b)
                local = e.split("@")[0]
                if not USERNAME_RE.match(local) or local in RESERVED:
                    raise Err(400, "Username must be 3-32 chars, lowercase letters, digits, dot, underscore.")
                throttle("reg:" + e, 5)
                phone = need_phone(b, require_phone())
                contact = str(b.get("contact_email", "")).strip().lower()
                if contact and (not re.match(r"^[^@\s]+@[^@\s]+\.[^@\s]+$", contact) or len(contact) > 120):
                    raise Err(400, "Enter a valid Gmail or Outlook email to receive your code.")
                name = re.sub(r"[\x00-\x1f\x7f:]", "", str(b.get("name", ""))).strip()[:60]
                if not name: raise Err(400, "Enter your name.")
                r = q("SELECT * FROM users WHERE email=?", e).fetchone()
                if r and r["verified"]:
                    raise Err(409, "An account with this email already exists.")
                if phone and q("SELECT 1 FROM users WHERE phone=? AND verified=1 AND email<>?", phone, e).fetchone():
                    raise Err(409, "That mobile number is already used by another account.")
                salt = os.urandom(16)
                if r:
                    q("UPDATE users SET name=?, salt=?, pw=?, phone=?, contact_email=? WHERE email=?",
                      name, salt, hashpw(pw, salt), phone, contact or None, e)
                else:
                    q("INSERT INTO users(id,email,name,salt,pw,phone,contact_email,created) VALUES(?,?,?,?,?,?,?,?)",
                      str(uuid.uuid4()), e, name, salt, hashpw(pw, salt), phone, contact or None, time.time())
                return {"ok": True, **send_code(e, "verify")}
            if p == "/verify":
                e = need_email(b); throttle("ver:" + e, 10)
                check_code(e, "verify", b.get("code", ""))
                q("UPDATE users SET verified=1 WHERE email=?", e)
                u = q("SELECT * FROM users WHERE email=?", e).fetchone()
                reg_device(u["id"], *device_of(b))
                return {"token": issue(u["id"]), "profile": profile(u)}
            if p in ("/login", "/login/confirm"):
                e = need_email(b); throttle("login:" + e)
                u = q("SELECT * FROM users WHERE email=?", e).fetchone()
                good = hmac.compare_digest(u["pw"] if u else b"", hashpw(str(b.get("password", "")), u["salt"] if u else DUMMY))
                if not u or not good:
                    raise Err(401, "Wrong email or password.")
                if not u["verified"]:
                    send_code(e, "verify")
                    raise Err(403, "Verify your email first. We sent you a new code.")
                did, dname = device_of(b)
                known = did and q("SELECT 1 FROM devices WHERE id=? AND uid=?", did, u["id"]).fetchone()
                others = q("SELECT COUNT(*) c FROM devices WHERE uid=? AND seen>?", u["id"], time.time() - 60 * 86400).fetchone()["c"]
                if did and not known and others:
                    if p == "/login":
                        return {"need_code": True, **send_code(e, "login", dname)}
                    check_code(e, "login", b.get("code", ""))
                reg_device(u["id"], did, dname)
                return {"token": issue(u["id"]), "profile": profile(u)}
            if p.startswith("/sync/"):
                ns = p[6:]
                d = str(b.get("data", ""))
                if ns not in ("calendar", "clock", "settings", "personal", "aurora", "notes"):
                    raise Err(400, "Unknown sync name.")
                if len(d) > 1_000_000:
                    raise Err(413, "Too large.")
                u = s.user()
                r = q("SELECT ver FROM sync WHERE uid=? AND ns=?", u["id"], ns).fetchone()
                ver = (r["ver"] if r else 0) + 1
                if q("SELECT COALESCE(SUM(LENGTH(data)),0) n FROM sync WHERE uid=? AND ns<>?", u["id"], ns).fetchone()["n"] + len(d) > 4_000_000:
                    raise Err(413, "Storage limit reached.")
                q("REPLACE INTO sync VALUES(?,?,?,?,?)", u["id"], ns, encrypt_sync(d), ver, time.time())
                return {"ver": ver}
            if p == "/password/change":
                u = s.user()
                new = need_pw({"password": b.get("new", "")})
                if not hmac.compare_digest(u["pw"], hashpw(str(b.get("old", "")), u["salt"])):
                    raise Err(401, "Current password is wrong.")
                salt = os.urandom(16)
                q("UPDATE users SET salt=?, pw=? WHERE id=?", salt, hashpw(new, salt), u["id"])
                q("DELETE FROM tokens WHERE uid=?", u["id"])
                return {"token": issue(u["id"])}
            if p == "/account/delete":
                u = s.user()
                if not hmac.compare_digest(u["pw"], hashpw(str(b.get("password", "")), u["salt"])):
                    raise Err(401, "Wrong password.")
                for t in ("tokens", "devices", "notes", "sync"):
                    q(f"DELETE FROM {t} WHERE uid=?", u["id"])
                q("DELETE FROM users WHERE id=?", u["id"])
                return {"ok": True}
            if p == "/devices":
                reg_device(s.user()["id"], *device_of({"device": b}))
                return {"ok": True}
            if p == "/reset":
                e = need_email(b); throttle("reset:" + e, 5)
                u = q("SELECT * FROM users WHERE email=? AND verified=1", e).fetchone()
                if u: send_code(e, "reset")
                return {"ok": True}
            if p == "/reset/confirm":
                e, pw = need_email(b), need_pw(b)
                throttle("rc:" + e, 10)
                check_code(e, "reset", b.get("code", ""))
                salt = os.urandom(16)
                q("UPDATE users SET salt=?, pw=? WHERE email=?", salt, hashpw(pw, salt), e)
                q("DELETE FROM tokens WHERE uid=(SELECT id FROM users WHERE email=?)", e)
                return {"ok": True}
            raise Err(404, "Not found")
        s.run(go)

    def log_message(s, *a): pass

def cli(argv):
    if argv[0] == "--list":
        for r in q("SELECT email,name,verified,created FROM users ORDER BY created"):
            print(r["email"], "|", r["name"], "| verified" if r["verified"] else "| unverified")
        print("database:", DBP); return
    if argv[0] == "--add" and len(argv) >= 4:
        e = need_email({"email": argv[1]}); salt = os.urandom(16); pw = need_pw({"password": argv[2]})
        q("REPLACE INTO users(id,email,name,salt,pw,verified,created) VALUES(COALESCE((SELECT id FROM users WHERE email=?),?),?,?,?,?,1,?)",
          e, str(uuid.uuid4()), e, argv[3][:60], salt, hashpw(pw, salt), time.time())
        print("account ready:", e); return
    print("usage: --add EMAIL PASSWORD NAME | --list")

if __name__ == "__main__":
    import sys
    if len(sys.argv) > 1:
        cli(sys.argv[1:]); sys.exit(0)
    print("database:", DBP, flush=True)
    print(f"Lutika ID server on http://{HOST}:{PORT} domain={DOMAIN}", flush=True)
    ThreadingHTTPServer((HOST, PORT), H).serve_forever()
