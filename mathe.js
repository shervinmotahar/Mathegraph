// Mathegraph – Rechenkern für die Handy-Version. Genaue Übertragung von Mathe.cs (Windows-App):
//   Parser, Ausdrucksbaum, Format (Textausgabe), Algebra (Vereinfachen, Ableiten, Integrieren),
//   Numerik (Fläche, Simpson, Bogenlänge, Volumen), Analyse (Kurvendiskussion, Schnittpunkte).
// Wird im Browser als globales Objekt `Mathe` geladen und in Node (test-mathe.js) per require().
'use strict';

(function (global) {

  const ok = v => typeof v === 'number' && isFinite(v);

  class FormelFehler extends Error {
    constructor(text) { super(text); this.name = 'FormelFehler'; }
  }

  // ------------------------------------------------------------------
  // Ausdrucksbaum
  // ------------------------------------------------------------------

  class Ausdruck {
    istZahl(w) { return this instanceof Zahl && this.w === w; }
    toString() { return Format.text(this); }
  }

  class Zahl extends Ausdruck {
    constructor(w) { super(); this.w = w; }
    wert() { return this.w; }
    enthaelt() { return false; }
    schluessel() { return Object.is(this.w, -0) ? '-0' : String(this.w); }
  }

  class Konst extends Ausdruck {
    constructor(name) { super(); this.name = name; this.w = name === 'pi' ? Math.PI : Math.E; }
    wert() { return this.w; }
    enthaelt() { return false; }
    schluessel() { return this.name; }
  }

  class Var extends Ausdruck {
    constructor(name) { super(); this.name = name; }
    wert(x) { return this.name === 'x' ? x : NaN; }
    enthaelt(v) { return v == null || v === this.name; }
    schluessel() { return '$' + this.name; }
  }

  class Neg extends Ausdruck {
    constructor(a) { super(); this.a = a; }
    wert(x) { return -this.a.wert(x); }
    enthaelt(v) { return this.a.enthaelt(v); }
    schluessel() { return '(-' + this.a.schluessel() + ')'; }
  }

  // Potenz, auch ungerade Wurzeln negativer Zahlen: (−8)^(1/3) = −2
  function pot(a, b) {
    if (a < 0 && b !== Math.floor(b) && isFinite(b)) {
      for (let q = 3; q <= 15; q += 2) {
        const p = b * q;
        if (Math.abs(p - Math.round(p)) < 1e-9) {
          const r = Math.pow(-a, b);
          return Math.round(p) % 2 === 0 ? r : -r;
        }
      }
      return NaN;
    }
    return Math.pow(a, b);
  }

  class Bin extends Ausdruck {
    constructor(op, a, b) { super(); this.op = op; this.a = a; this.b = b; }
    wert(x) {
      const a = this.a.wert(x), b = this.b.wert(x);
      switch (this.op) {
        case '+': return a + b;
        case '-': return a - b;
        case '*': return a * b;
        case '/': return a / b;
        default: return pot(a, b);
      }
    }
    enthaelt(v) { return this.a.enthaelt(v) || this.b.enthaelt(v); }
    schluessel() { return '(' + this.a.schluessel() + this.op + this.b.schluessel() + ')'; }
  }

  function rechne(name, a) {
    switch (name) {
      case 'sin': return Math.sin(a);
      case 'cos': return Math.cos(a);
      case 'tan': return Math.tan(a);
      case 'cot': return 1 / Math.tan(a);
      case 'arcsin': return Math.asin(a);
      case 'arccos': return Math.acos(a);
      case 'arctan': return Math.atan(a);
      case 'sinh': return Math.sinh(a);
      case 'cosh': return Math.cosh(a);
      case 'tanh': return Math.tanh(a);
      case 'exp': return Math.exp(a);
      case 'ln': return Math.log(a);
      case 'log': return Math.log10(a);
      case 'abs': return Math.abs(a);
      default: return NaN;
    }
  }

  class Fn extends Ausdruck {
    constructor(name, a) { super(); this.name = name; this.a = a; }
    wert(x) { return rechne(this.name, this.a.wert(x)); }
    enthaelt(v) { return this.a.enthaelt(v); }
    schluessel() { return this.name + '(' + this.a.schluessel() + ')'; }
  }

  // ------------------------------------------------------------------
  // Parser
  // ------------------------------------------------------------------

  const Parser = (() => {
    const funktionen = ['arcsin', 'arccos', 'arctan', 'asin', 'acos', 'atan', 'sinh', 'cosh', 'tanh',
      'sin', 'cos', 'tan', 'cot', 'exp', 'ln', 'log', 'lg', 'sqrt', 'wurzel', 'abs', 'betrag'];
    const namen = funktionen.concat(['pi', 'e', 'x']).map((n, i) => ({ n, i }))
      .sort((p, q) => q.n.length - p.n.length || p.i - q.i).map(p => p.n);
    const hochzahlen = '⁰¹²³⁴⁵⁶⁷⁸⁹';
    const istBuchstabe = c => /\p{L}/u.test(c);
    const istZiffer = c => c >= '0' && c <= '9';

    function lies(s) {
      if (s == null || s.trim().length === 0) throw new FormelFehler('Bitte eine Formel eingeben, z. B. x^2 − 2x.');
      const gl = s.lastIndexOf('=');
      if (gl >= 0) s = s.substring(gl + 1);
      if (s.trim().length === 0) throw new FormelFehler('Nach dem „=“ fehlt die Formel.');
      const l = new Leser(zerlege(s));
      const e = l.summe();
      const rest = l.aktuell;
      if (rest.art === 'Zu') throw new FormelFehler('Eine schließende Klammer ist zu viel.');
      if (rest.art !== 'Ende') throw new FormelFehler('Unerwartet: „' + rest.text + '“');
      return e;
    }

    function zerlege(s) {
      // Hochgestellte Ziffern (x², x⁻¹) in ^(…) umwandeln
      let sb = '';
      for (let i = 0; i < s.length; i++) {
        if (hochzahlen.indexOf(s[i]) >= 0 || s[i] === '⁻') {
          sb += '^(';
          while (i < s.length && (hochzahlen.indexOf(s[i]) >= 0 || s[i] === '⁻')) {
            sb += s[i] === '⁻' ? '-' : String(hochzahlen.indexOf(s[i]));
            i++;
          }
          sb += ')';
          i--;
        } else sb += s[i];
      }
      s = sb;

      const t = [];
      let p = 0;
      while (p < s.length) {
        const c = s[p];
        if (/\s/.test(c)) { p++; continue; }
        if (istZiffer(c) || c === '.' || c === ',') {
          const start = p;
          let trenner = false;
          while (p < s.length && (istZiffer(s[p]) || ((s[p] === '.' || s[p] === ',') && !trenner))) {
            if (s[p] === '.' || s[p] === ',') trenner = true;
            p++;
          }
          const roh = s.substring(start, p), zt = roh.replace(',', '.');
          const w = Number(zt);
          if (zt === '.' || !isFinite(w)) throw new FormelFehler('Zahl nicht lesbar: „' + roh + '“');
          t.push({ art: 'Zahl', text: roh, wert: w });
          continue;
        }
        if (c === 'π') { t.push({ art: 'Name', text: 'pi' }); p++; continue; }
        if (c === '√') { t.push({ art: 'Name', text: 'sqrt' }); p++; continue; }
        if (istBuchstabe(c)) {
          const start = p;
          while (p < s.length && istBuchstabe(s[p]) && s[p] !== 'π') p++;
          let wort = s.substring(start, p).toLowerCase();
          // Buchstabenfolge in bekannte Namen zerlegen: "xsin" → x, sin
          while (wort.length > 0) {
            const n = namen.find(k => wort.startsWith(k));
            if (n === undefined) {
              let unbekannt = wort;
              for (const k of namen) {
                const ix = wort.indexOf(k);
                if (ix > 0 && ix < unbekannt.length) unbekannt = wort.substring(0, ix);
              }
              throw new FormelFehler('Unbekannt: „' + unbekannt + '“. Erlaubt sind x, Zahlen, π, e und Funktionen wie sin, ln, sqrt.');
            }
            t.push({ art: 'Name', text: n });
            wort = wort.substring(n.length);
          }
          continue;
        }
        let op = null;
        switch (c) {
          case '+': op = '+'; break;
          case '-': case '−': case '–': op = '-'; break;
          case '*': case '·': case '×': case '⋅': case '∙': op = '*'; break;
          case '/': case '÷': case ':': op = '/'; break;
          case '^': op = '^'; break;
        }
        if (op !== null) { t.push({ art: 'Op', text: op }); p++; continue; }
        if (c === '(' || c === '[' || c === '{') { t.push({ art: 'Auf', text: c }); p++; continue; }
        if (c === ')' || c === ']' || c === '}') { t.push({ art: 'Zu', text: c }); p++; continue; }
        if (c === '|') { t.push({ art: 'Strich', text: '|' }); p++; continue; }
        throw new FormelFehler('Unerwartetes Zeichen: „' + c + '“');
      }
      t.push({ art: 'Ende', text: 'Ende' });
      return t;
    }

    class Leser {
      constructor(tokens) { this.t = tokens; this.i = 0; this.betrag = 0; }
      get aktuell() { return this.t[this.i]; }
      istOp(op) { return this.t[this.i].art === 'Op' && this.t[this.i].text === op; }

      summe() {
        let e = this.produkt();
        while (this.istOp('+') || this.istOp('-')) {
          const op = this.t[this.i].text;
          this.i++;
          e = new Bin(op, e, this.produkt());
        }
        return e;
      }

      produkt() {
        let e = this.vorzeichen();
        for (;;) {
          const a = this.t[this.i].art;
          if (this.istOp('*') || this.istOp('/')) {
            const op = this.t[this.i].text;
            this.i++;
            e = new Bin(op, e, this.vorzeichen());
          } else if (a === 'Zahl' || a === 'Name' || a === 'Auf' || (a === 'Strich' && this.betrag === 0))
            e = new Bin('*', e, this.potenz());   // 2x, 3(x+1), x sin(x)
          else break;
        }
        return e;
      }

      vorzeichen() {
        if (this.istOp('-')) { this.i++; return new Neg(this.vorzeichen()); }
        if (this.istOp('+')) { this.i++; return this.vorzeichen(); }
        return this.potenz();
      }

      potenz() {
        const b = this.primaer();
        if (this.istOp('^')) {
          this.i++;
          if (this.t[this.i].art === 'Ende') throw new FormelFehler('Nach „^“ fehlt der Exponent.');
          return new Bin('^', b, this.vorzeichen());
        }
        return b;
      }

      erwarte(art, zeichen) {
        if (this.t[this.i].art !== art)
          throw new FormelFehler(this.t[this.i].art === 'Ende' ? 'Es fehlt ein „' + zeichen + '“.'
            : 'Erwartet „' + zeichen + '“, gefunden „' + this.t[this.i].text + '“.');
        this.i++;
      }

      primaer() {
        const k = this.t[this.i];
        switch (k.art) {
          case 'Zahl':
            this.i++;
            return new Zahl(k.wert);
          case 'Auf': {
            this.i++;
            if (this.t[this.i].art === 'Zu') throw new FormelFehler('Leere Klammer.');
            const e = this.summe();
            this.erwarte('Zu', ')');
            return e;
          }
          case 'Strich': {
            this.i++;
            this.betrag++;
            const e = this.summe();
            this.betrag--;
            this.erwarte('Strich', '|');
            return new Fn('abs', e);
          }
          case 'Name': {
            this.i++;
            if (k.text === 'x') return new Var('x');
            if (k.text === 'pi' || k.text === 'e') return new Konst(k.text);
            let hoch = null;
            if (this.istOp('^')) { this.i++; hoch = this.primaer(); }
            let arg;
            const a = this.t[this.i].art;
            if (a === 'Auf') {
              this.i++;
              if (this.t[this.i].art === 'Zu') throw new FormelFehler('Bei „' + k.text + '“ fehlt das Argument.');
              arg = this.summe();
              this.erwarte('Zu', ')');
            } else if (a === 'Zahl' || a === 'Name' || a === 'Strich') arg = this.potenz();
            else throw new FormelFehler('Bei „' + k.text + '“ fehlt das Argument, z. B. ' + k.text + '(x).');
            const r = macheFn(k.text, arg);
            return hoch === null ? r : new Bin('^', r, hoch);
          }
          case 'Ende': throw new FormelFehler('Die Formel ist unvollständig.');
          case 'Zu': throw new FormelFehler('Unerwartete schließende Klammer.');
          default: throw new FormelFehler('Unerwartet: „' + k.text + '“');
        }
      }
    }

    function macheFn(name, arg) {
      switch (name) {
        case 'sqrt': case 'wurzel': return new Bin('^', arg, new Zahl(0.5));
        case 'asin': name = 'arcsin'; break;
        case 'acos': name = 'arccos'; break;
        case 'atan': name = 'arctan'; break;
        case 'lg': name = 'log'; break;
        case 'betrag': name = 'abs'; break;
      }
      return new Fn(name, arg);
    }

    return { lies };
  })();

  // ------------------------------------------------------------------
  // Ausgabe als Text
  // ------------------------------------------------------------------

  const Format = (() => {
    const hoch = '⁰¹²³⁴⁵⁶⁷⁸⁹';

    // Stufen: 1 Summe, 2 Vorzeichen, 3 Produkt, 4 Potenz, 5 Atom
    function text(e) { return T(e, 0); }
    const K = (s, stufe, mind) => stufe < mind ? '(' + s + ')' : s;

    function T(e, mind) {
      if (e instanceof Zahl) {
        const zt = zahlText(e.w);
        return K(zt, e.w < 0 ? 2 : zt.indexOf('/') >= 0 ? 3 : 5, mind);
      }
      if (e instanceof Konst) return e.name === 'pi' ? 'π' : 'e';
      if (e instanceof Var) return e.name;
      if (e instanceof Neg) return K('−' + T(e.a, 3), 2, mind);
      if (e instanceof Fn) {
        if (e.name === 'abs') return '|' + T(e.a, 0) + '|';
        if (e.a instanceof Fn && e.a.name === 'abs') return e.name + T(e.a, 0);   // ln|x|
        return e.name + '(' + T(e.a, 0) + ')';
      }
      const b = e;
      switch (b.op) {
        case '+': return K(T(b.a, 1) + ' + ' + T(b.b, 1), 1, mind);
        case '-': return K(T(b.a, 1) + ' − ' + T(b.b, 3), 1, mind);
        case '*': {
          const l = T(b.a, 3), r = T(b.b, 3);
          const impl = implizitLinks(b.a) && r.length > 0 &&
            ((/\p{L}/u.test(r[0]) && !(r[0] === 'e' && b.a instanceof Konst)) || '(√π|'.indexOf(r[0]) >= 0);
          return K(l + (impl ? '' : '·') + r, 3, mind);
        }
        case '/': return K(T(b.a, 3) + '/' + T(b.b, 4), 3, mind);
        default: {
          const ez = b.b instanceof Zahl ? b.b : null;
          if (ez && ez.w === 0.5) {
            const atom = b.a instanceof Var || b.a instanceof Konst || (b.a instanceof Zahl && b.a.w >= 0);
            return atom ? '√' + T(b.a, 5) : '√(' + T(b.a, 0) + ')';
          }
          if (ez && ez.w >= 2 && ez.w < 100 && ez.w === Math.floor(ez.w)) {
            let hz = '';
            for (const c of String(ez.w)) hz += hoch[c.charCodeAt(0) - 48];
            if (b.a instanceof Fn && b.a.name !== 'abs') return b.a.name + hz + '(' + T(b.a.a, 0) + ')';   // sin²(x)
            return K(T(b.a, 5) + hz, 4, mind);
          }
          if (ez && ez.w !== Math.floor(ez.w)) {
            const br = Algebra.bruch(ez.w, 12);
            if (br) return K(T(b.a, 5) + '^(' + (br.z < 0 ? '−' : '') + Math.abs(br.z) + '/' + br.n + ')', 4, mind);   // x^(3/2)
          }
          return K(T(b.a, 5) + '^' + T(b.b, 5), 4, mind);
        }
      }
    }

    function implizitLinks(a) {
      if (a instanceof Zahl) return a.w >= 0 && zahlText(a.w).indexOf('/') < 0;
      if (a instanceof Konst) return a.name === 'pi';
      return a instanceof Bin && a.op === '*' && implizitLinks(a.a) && a.b instanceof Konst && a.b.name === 'pi';
    }

    // wie .NET "G10" (de-DE): höchstens 10 gültige Stellen, sonst wissenschaftlich
    function g10(w) {
      if (w === 0) return '0';
      const [m0, x0] = w.toExponential(9).split('e');
      const ex = Number(x0);
      let s;
      if (ex >= 10 || ex < -5) {
        const m = m0.indexOf('.') >= 0 ? m0.replace(/0+$/, '').replace(/\.$/, '') : m0;
        s = m + 'E' + (ex < 0 ? '-' : '+') + String(Math.abs(ex)).padStart(2, '0');
      } else s = String(Number(w.toPrecision(10)));
      return s.replace('.', ',');
    }

    function zahlText(w) {
      if (Number.isNaN(w)) return 'nicht definiert';
      if (w === Infinity) return '∞';
      if (w === -Infinity) return '−∞';
      let s;
      const br = w === Math.floor(w) ? null : Algebra.bruch(w, 1000);
      if (w === Math.floor(w) && Math.abs(w) < 1e15) s = w.toFixed(0);
      else if (br && !Algebra.abbrechend(br.n)) s = br.z + '/' + br.n;   // 1/3, aber 0,5
      else s = g10(w);
      return s.replace(/-/g, '−');
    }

    // „0.###E+0“
    function expo(w, st) {
      let [m, x] = w.toExponential(st).split('e');
      if (m.indexOf('.') >= 0) m = m.replace(/0+$/, '').replace(/\.$/, '');
      return (m + 'E' + x).replace('.', ',');
    }

    // Zahl mit höchstens `stellen` Nachkommastellen
    function dezimal(w, stellen) {
      if (!ok(w)) return zahlText(w);
      const a = Math.abs(w);
      let s;
      if (a !== 0 && (a >= 1e9 || a < Math.pow(10, -stellen))) s = expo(w, 3);
      else {
        s = w.toFixed(stellen);
        if (s.indexOf('.') >= 0) s = s.replace(/0+$/, '').replace(/\.$/, '');
        if (s === '-0') s = '0';
        s = s.replace('.', ',');
      }
      return s.replace(/-/g, '−');
    }

    // Hinweis auf einen „schönen“ exakten Wert: 8/3, 3π/2, √3, 2√2 …
    function exakt(w) {
      if (!ok(w) || w === Math.round(w)) return null;
      const vz = w < 0 ? '−' : '';
      let br = Algebra.bruch(w, 100);
      if (br && br.n > 1) return vz + Math.abs(br.z) + '/' + br.n;
      br = Algebra.bruch(w / Math.PI, 12);
      if (br) {
        const zs = Math.abs(br.z) === 1 ? 'π' : Math.abs(br.z) + 'π';
        return vz + zs + (br.n > 1 ? '/' + br.n : '');
      }
      for (let r = 2; r <= 30; r++) {
        if (Math.sqrt(r) === Math.floor(Math.sqrt(r))) continue;
        br = Algebra.bruch(Math.abs(w) / Math.sqrt(r), 6);
        if (br && br.z > 0 && br.z <= 20) return vz + (br.z === 1 ? '' : String(br.z)) + '√' + r + (br.n > 1 ? '/' + br.n : '');
      }
      return null;
    }

    // Rechenrauschen wie sin(π) = 1,2E−16 als 0 zeigen (Koordinaten, Nullstellen, Steigungen)
    const glatt = w => Math.abs(w) < 1e-10 ? 0 : w;

    function wert(w) {
      w = glatt(w);
      const s = dezimal(w, 4), ex = exakt(w);
      return ex !== null ? s + ' (' + ex + ')' : s;
    }

    const punkt = (name, x, y) => name + '(' + dezimal(glatt(x), 4) + ' | ' + dezimal(glatt(y), 4) + ')';

    function gerade(m, b) {
      if (Math.abs(m) < 1e-12) return dezimal(b, 4);
      let s = Math.abs(m - 1) < 1e-12 ? 'x' : Math.abs(m + 1) < 1e-12 ? '−x' : dezimal(m, 4) + 'x';
      if (Math.abs(b) >= 5e-5) s += (b < 0 ? ' − ' : ' + ') + dezimal(Math.abs(b), 4);
      return s;
    }

    return { text, zahlText, dezimal, exakt, wert, punkt, gerade, expo };
  })();

  // ------------------------------------------------------------------
  // Algebra
  // ------------------------------------------------------------------

  const Algebra = (() => {
    class Produktform {
      constructor() { this.koef = 1; this.f = []; }
      dazu(basis, exp) {
        const k = basis.schluessel();
        for (const f of this.f)
          if (f.basis.schluessel() === k) { f.exp = summe(new Bin('+', f.exp, exp)); return; }
        this.f.push({ basis, exp });
      }
    }

    function vereinfache(e) {
      if (e instanceof Zahl || e instanceof Konst || e instanceof Var) return e;
      if (e instanceof Neg) return summe(new Neg(vereinfache(e.a)));
      if (e instanceof Fn) return funktion(e.name, vereinfache(e.a));
      const a = vereinfache(e.a), c = vereinfache(e.b);
      switch (e.op) {
        case '+': case '-': return summe(new Bin(e.op, a, c));
        case '*': case '/': return produkt(new Bin(e.op, a, c));
        default: return potenz(a, c);
      }
    }

    const istGanz = v => ok(v) && Math.abs(v) < 1e12 && Math.abs(v - Math.round(v)) < 1e-10;

    function bruch(w, maxNenner) {
      if (!ok(w) || Math.abs(w) > 1e12) return null;
      for (let d = 1; d <= maxNenner; d++) {
        const t = w * d, r = Math.round(t);
        if (Math.abs(t - r) < 1e-9 * Math.max(1, Math.abs(t))) return { z: r, n: d };
      }
      return null;
    }

    function abbrechend(n) {
      if (n < 1) return false;
      while (n % 2 === 0) n /= 2;
      while (n % 5 === 0) n /= 5;
      return n === 1;
    }
    const dezimalfreundlich = n => n > 8 && abbrechend(n);

    function summe(e) {
      const roh = [];
      terme(e, 1, roh);
      let liste = [];
      const index = new Map();
      for (const t of roh) {
        const alt = index.get(t.schluessel);
        if (alt) alt.k += t.k;
        else { index.set(t.schluessel, t); liste.push(t); }
      }
      liste = liste.filter(t => t.k !== 0 && !(Math.abs(t.k) < 1e-13));
      liste = liste.map((t, i) => ({ t, i })).sort((p, q) => (q.t.grad - p.t.grad) || (p.i - q.i)).map(p => p.t);
      if (liste.length === 0) return new Zahl(0);
      // „1 − x²“ statt „−x² + 1“
      const letzter = liste[liste.length - 1];
      if (liste.length > 1 && liste[0].k < 0 && letzter.k > 0 && letzter.f.length === 0) {
        liste.pop();
        liste.unshift(letzter);
      }
      let r = null;
      for (const t of liste) {
        if (r === null) { r = baue(t.k, t.f); continue; }
        if (t.k < 0) r = new Bin('-', r, baue(-t.k, t.f));
        else r = new Bin('+', r, baue(t.k, t.f));
      }
      return r;
    }

    function terme(e, vz, l) {
      if (e instanceof Bin && e.op === '+') { terme(e.a, vz, l); terme(e.b, vz, l); return; }
      if (e instanceof Bin && e.op === '-') { terme(e.a, vz, l); terme(e.b, -vz, l); return; }
      if (e instanceof Neg) { terme(e.a, -vz, l); return; }
      const p = new Produktform();
      sammle(e, false, p);
      // Zahl mal Summe ausmultiplizieren: 2(x + 1) → 2x + 2
      if (p.f.length === 1 && p.f[0].exp.istZahl(1)) {
        const sb = p.f[0].basis;
        if (sb instanceof Bin && (sb.op === '+' || sb.op === '-')) { terme(sb, vz * p.koef, l); return; }
      }
      const t = { k: vz * p.koef, f: p.f };
      if (p.f.length === 0) { t.schluessel = '#'; t.grad = -1000; }
      else {
        const rest = baue(1, p.f);
        t.schluessel = rest.schluessel();
        t.grad = grad(rest);
      }
      l.push(t);
    }

    function grad(e) {
      if (e instanceof Var) return 1;
      if (!e.enthaelt(null)) return 0;
      if (e instanceof Neg) return grad(e.a);
      if (e instanceof Bin) {
        if (e.op === '^' && e.a instanceof Var && e.b instanceof Zahl) return e.b.w;
        if (e.op === '*') return grad(e.a) + grad(e.b);
        if (e.op === '/') return grad(e.a) - grad(e.b);
      }
      return 0.5;
    }

    function produkt(e) {
      const p = new Produktform();
      sammle(e, false, p);
      // Zahl mal Summe: (2x + 2)/4 → x/2 + 1/2
      if (p.f.length === 1 && p.f[0].exp.istZahl(1)) {
        const sb = p.f[0].basis;
        if (sb instanceof Bin && (sb.op === '+' || sb.op === '-')) return summe(new Bin('*', new Zahl(p.koef), sb));
      }
      return baue(p.koef, p.f);
    }

    function sammle(e, unten, p) {
      if (e instanceof Zahl) { if (unten) p.koef /= e.w; else p.koef *= e.w; return; }
      if (e instanceof Neg) { p.koef = -p.koef; sammle(e.a, unten, p); return; }
      if (e instanceof Bin && e.op === '*') { sammle(e.a, unten, p); sammle(e.b, unten, p); return; }
      if (e instanceof Bin && e.op === '/') { sammle(e.a, unten, p); sammle(e.b, !unten, p); return; }
      let basis = e, exp = new Zahl(1);
      if (e instanceof Bin && e.op === '^') { basis = e.a; exp = e.b; }
      if (unten) exp = summe(new Neg(exp));
      p.dazu(basis, exp);
    }

    function gewicht(f) {
      const b = f.basis;
      if ((b instanceof Zahl || b instanceof Konst) && f.exp.enthaelt(null)) return 3;   // e^x, 2^x hinter x
      if (b instanceof Konst) return 0;
      if (b instanceof Var) return 1;
      if (b instanceof Fn) return 2;
      return 4;
    }

    const hochF = (b, e) => e.istZahl(1) ? b : new Bin('^', b, e);

    function baue(koef, fs) {
      if (koef === 0) return new Zahl(0);
      if (!ok(koef)) return new Zahl(koef);
      const oben = [], unten = [];
      const sortiert = fs.map((f, i) => ({ f, i })).sort((p, q) => (gewicht(p.f) - gewicht(q.f)) || (p.i - q.i)).map(p => p.f);
      for (const f of sortiert) {
        if (f.exp.istZahl(0)) continue;
        if (f.exp instanceof Zahl && f.exp.w < 0) unten.push(hochF(f.basis, new Zahl(-f.exp.w)));
        else oben.push(hochF(f.basis, f.exp));
      }
      // reine Zahl bleibt eine Zahl (wichtig für Exponenten wie −1 oder 1/2)
      if (oben.length === 0 && unten.length === 0) return new Zahl(koef);
      const neg = koef < 0;
      const k = Math.abs(koef);
      let zk = k, nk = 1;
      const br = bruch(k, 1000);
      if (br && !dezimalfreundlich(br.n)) { zk = br.z; nk = br.n; }
      let o = null;
      if (zk !== 1 || oben.length === 0) o = new Zahl(zk);
      for (const a of oben) o = o === null ? a : new Bin('*', o, a);
      let u = null;
      if (nk !== 1) u = new Zahl(nk);
      for (const a of unten) u = u === null ? a : new Bin('*', u, a);
      const r = u === null ? o : new Bin('/', o, u);
      return neg ? new Neg(r) : r;
    }

    function potenz(a, c) {
      const cz = c instanceof Zahl ? c : null, az = a instanceof Zahl ? a : null;
      if (cz) {
        if (cz.w === 0) return new Zahl(1);
        if (cz.w === 1) return a;
        const ganz = cz.w === Math.floor(cz.w);
        if (az) {
          const r = pot(az.w, cz.w);
          if ((ganz && Math.abs(cz.w) <= 64) || istGanz(r)) return new Zahl(istGanz(r) ? Math.round(r) : r);
        }
        if (ganz) {
          if (a instanceof Bin && a.op === '^') return potenz(a.a, produkt(new Bin('*', a.b, c)));
          if ((a instanceof Bin && (a.op === '*' || a.op === '/')) || a instanceof Neg) {
            const p = new Produktform();
            sammle(a, false, p);
            const q = p.f.map(f => ({ basis: f.basis, exp: produkt(new Bin('*', f.exp, c)) }));
            return baue(pot(p.koef, cz.w), q);
          }
        }
      }
      if (az && az.w === 1) return new Zahl(1);
      if (az && az.w === 0 && cz && cz.w > 0) return new Zahl(0);
      return new Bin('^', a, c);
    }

    function funktion(name, a) {
      if (!a.enthaelt(null)) {
        const v = rechne(name, a.wert(0));
        if (istGanz(v)) return new Zahl(Math.round(v));
      }
      if (a instanceof Fn) {
        if (name === 'exp' && a.name === 'ln') return a.a;
        if (name === 'ln' && a.name === 'exp') return a.a;
        if (name === 'abs' && a.name === 'abs') return a;
      }
      if (name === 'ln' && a instanceof Bin && a.op === '^' && a.a instanceof Konst && a.a.name === 'e') return a.b;
      return new Fn(name, a);
    }

    // ---------- Ableiten ----------

    const ableiten = (e, v) => vereinfache(D(e, v));
    const Add = (a, b) => new Bin('+', a, b), Sub = (a, b) => new Bin('-', a, b),
      Mul = (a, b) => new Bin('*', a, b), Div = (a, b) => new Bin('/', a, b),
      Pow = (a, b) => new Bin('^', a, b), Z = w => new Zahl(w), F = (n, a) => new Fn(n, a);

    function D(e, v) {
      if (!e.enthaelt(v)) return Z(0);
      if (e instanceof Var) return Z(1);
      if (e instanceof Neg) return new Neg(D(e.a, v));
      if (e instanceof Bin) {
        switch (e.op) {
          case '+': case '-': return new Bin(e.op, D(e.a, v), D(e.b, v));
          case '*': return Add(Mul(D(e.a, v), e.b), Mul(e.a, D(e.b, v)));
          case '/':
            if (!e.b.enthaelt(v)) return Div(D(e.a, v), e.b);
            return Div(Sub(Mul(D(e.a, v), e.b), Mul(e.a, D(e.b, v))), Pow(e.b, Z(2)));
          default:
            if (!e.b.enthaelt(v)) return Mul(Mul(e.b, Pow(e.a, Sub(e.b, Z(1)))), D(e.a, v));
            if (!e.a.enthaelt(v)) return Mul(Mul(e, F('ln', e.a)), D(e.b, v));
            return Mul(e, Add(Mul(D(e.b, v), F('ln', e.a)), Div(Mul(e.b, D(e.a, v)), e.a)));
        }
      }
      const u = e.a;
      let aussen;
      switch (e.name) {
        case 'sin': aussen = F('cos', u); break;
        case 'cos': aussen = new Neg(F('sin', u)); break;
        case 'tan': aussen = Div(Z(1), Pow(F('cos', u), Z(2))); break;
        case 'cot': aussen = new Neg(Div(Z(1), Pow(F('sin', u), Z(2)))); break;
        case 'arcsin': aussen = Div(Z(1), Pow(Sub(Z(1), Pow(u, Z(2))), Z(0.5))); break;
        case 'arccos': aussen = new Neg(Div(Z(1), Pow(Sub(Z(1), Pow(u, Z(2))), Z(0.5)))); break;
        case 'arctan': aussen = Div(Z(1), Add(Z(1), Pow(u, Z(2)))); break;
        case 'sinh': aussen = F('cosh', u); break;
        case 'cosh': aussen = F('sinh', u); break;
        case 'tanh': aussen = Div(Z(1), Pow(F('cosh', u), Z(2))); break;
        case 'exp': aussen = F('exp', u); break;
        case 'ln': aussen = Div(Z(1), u); break;
        case 'log': aussen = Div(Z(1), Mul(u, F('ln', Z(10)))); break;
        case 'abs': aussen = Div(F('abs', u), u); break;
        default: throw new FormelFehler('Ableitung von ' + e.name + ' unbekannt.');
      }
      return Mul(aussen, D(u, v));
    }

    // ---------- Integrieren ----------

    const U = '#u';

    function integrieren(f) {
      const fv = vereinfache(f);
      let r = null;
      try { r = I(fv, 'x', 0); } catch (err) { if (!(err instanceof FormelFehler)) throw err; r = null; }
      if (r === null) {
        const ex = vereinfache(ausmultiplizieren(fv));
        if (ex.schluessel() !== fv.schluessel())
          try { r = I(ex, 'x', 0); } catch (err) { if (!(err instanceof FormelFehler)) throw err; r = null; }
      }
      if (r === null) return null;
      r = vereinfache(r);
      return pruefe(r, f) ? r : null;
    }

    function pruefe(stamm, f) {
      const d = ableiten(stamm, 'x');
      let n = 0;
      for (const x of [-3.3, -2.1, -1.37, -0.71, -0.23, 0.05, 0.31, 0.77, 1.29, 1.83, 2.6, 3.7, 5.3, 7.9]) {
        const a = f.wert(x), b = d.wert(x);
        if (!ok(a) || !ok(b)) continue;
        if (Math.abs(a - b) > 1e-6 * (1 + Math.abs(a))) return false;
        n++;
      }
      return n >= 3;
    }

    function ersetze(e, name, durch) {
      if (e instanceof Var) return e.name === name ? durch : e;
      if (!e.enthaelt(name)) return e;
      if (e instanceof Neg) return new Neg(ersetze(e.a, name, durch));
      if (e instanceof Fn) return new Fn(e.name, ersetze(e.a, name, durch));
      return new Bin(e.op, ersetze(e.a, name, durch), ersetze(e.b, name, durch));
    }

    // Steigung, wenn u linear in v ist, sonst null
    function linear(u, v) {
      const s = ableiten(u, v);
      return !s.enthaelt(v) && !s.istZahl(0) ? s : null;
    }

    function I(e, v, tiefe) {
      if (tiefe > 10) return null;
      if (!e.enthaelt(v)) return Mul(e, new Var(v));
      if (e instanceof Bin && (e.op === '+' || e.op === '-')) {
        const l = I(e.a, v, tiefe);
        if (l === null) return null;
        const r = I(e.b, v, tiefe);
        if (r === null) return null;
        return new Bin(e.op, l, r);
      }
      if (e instanceof Neg) {
        const r = I(e.a, v, tiefe);
        return r === null ? null : new Neg(r);
      }
      const p = new Produktform();
      sammle(e, false, p);
      const konst = [], xf = [];
      for (const f of p.f) (f.basis.enthaelt(v) || f.exp.enthaelt(v) ? xf : konst).push(f);
      const k = baue(p.koef, konst);

      let erg = null;
      if (xf.length === 1) erg = einFaktor(xf[0], v);
      if (erg === null) erg = substitution(xf, v, tiefe);
      if (erg === null) {
        const rest = baue(1, xf);
        const ex = vereinfache(ausmultiplizieren(rest));
        if (ex.schluessel() !== rest.schluessel()) erg = I(ex, v, tiefe + 1);
      }
      if (erg === null) erg = partiell(xf, v, tiefe);
      if (erg === null) return null;
      return k.istZahl(1) ? erg : Mul(k, erg);
    }

    function einFaktor(f, v) {
      const b = f.basis, n = f.exp;
      let p;
      if (!n.enthaelt(v)) {
        const fb = b instanceof Fn ? b : null;
        if (n.istZahl(1) && fb && (p = linear(fb.a, v))) {
          const g = fnStamm(fb.name, fb.a);
          if (g !== null) return Div(g, p);
        }
        if ((p = linear(b, v))) {
          if (n.istZahl(-1)) return Div(F('ln', F('abs', b)), p);
          const n1 = vereinfache(Add(n, Z(1)));
          return Div(Pow(b, n1), Mul(n1, p));
        }
        const nz = n instanceof Zahl ? n : null;
        if (fb && nz && (p = linear(fb.a, v))) {
          const u = fb.a;
          let g = null;
          if (fb.name === 'sin' && nz.w === 2) g = Sub(Div(u, Z(2)), Div(F('sin', Mul(Z(2), u)), Z(4)));
          if (fb.name === 'cos' && nz.w === 2) g = Add(Div(u, Z(2)), Div(F('sin', Mul(Z(2), u)), Z(4)));
          if (fb.name === 'tan' && nz.w === 2) g = Sub(F('tan', u), u);
          if (fb.name === 'cos' && nz.w === -2) g = F('tan', u);
          if (fb.name === 'sin' && nz.w === -2) g = new Neg(F('cot', u));
          if (fb.name === 'cosh' && nz.w === -2) g = F('tanh', u);
          if (g !== null) return Div(g, p);
        }
        if (nz && (nz.w === -1 || nz.w === -0.5)) return quadratisch(b, nz.w, v);
        return null;
      }
      if (!b.enthaelt(v) && (p = linear(n, v))) return Div(Pow(b, n), Mul(p, F('ln', b)));   // a^(px+q)
      return null;
    }

    function fnStamm(name, u) {
      switch (name) {
        case 'sin': return new Neg(F('cos', u));
        case 'cos': return F('sin', u);
        case 'tan': return new Neg(F('ln', F('abs', F('cos', u))));
        case 'cot': return F('ln', F('abs', F('sin', u)));
        case 'exp': return F('exp', u);
        case 'ln': return Sub(Mul(u, F('ln', u)), u);
        case 'log': return Div(Sub(Mul(u, F('ln', u)), u), F('ln', Z(10)));
        case 'sinh': return F('cosh', u);
        case 'cosh': return F('sinh', u);
        case 'tanh': return F('ln', F('cosh', u));
        case 'arctan': return Sub(Mul(u, F('arctan', u)), Div(F('ln', Add(Z(1), Pow(u, Z(2)))), Z(2)));
        case 'arcsin': return Add(Mul(u, F('arcsin', u)), Pow(Sub(Z(1), Pow(u, Z(2))), Z(0.5)));
        case 'arccos': return Sub(Mul(u, F('arccos', u)), Pow(Sub(Z(1), Pow(u, Z(2))), Z(0.5)));
        case 'abs': return Div(Mul(u, F('abs', u)), Z(2));
        default: return null;
      }
    }

    // 1/(a v² + b v + c) und 1/√(a v² + b v + c)
    function quadratisch(q, hochW, v) {
      const d1 = ableiten(q, v), d2 = ableiten(d1, v);
      if (d2.enthaelt(null) || d2.istZahl(0)) return null;
      const a = d2.wert(0) / 2;
      const b = vereinfache(ersetze(d1, v, Z(0))).wert(0);
      const c = vereinfache(ersetze(q, v, Z(0))).wert(0);
      if (Number.isNaN(a) || Number.isNaN(b) || Number.isNaN(c)) return null;
      const x = new Var(v);
      if (hochW === -1) {
        const disk = 4 * a * c - b * b;
        if (disk > 1e-12) {
          const w = potenz(Z(disk), Z(0.5));
          return Mul(Div(Z(2), w), F('arctan', Div(Add(Mul(Z(2 * a), x), Z(b)), w)));
        }
        if (disk < -1e-12) {
          const s = Math.sqrt(-disk), r1 = (-b + s) / (2 * a), r2 = (-b - s) / (2 * a);
          return Div(Sub(F('ln', F('abs', Sub(x, Z(r1)))), F('ln', F('abs', Sub(x, Z(r2))))), Z(a * (r1 - r2)));
        }
        return Div(Z(-1), Mul(Z(a), Sub(x, Z(-b / (2 * a)))));
      }
      if (a < 0) {
        const m = -a, disk = b * b + 4 * m * c;
        if (disk <= 0) return null;
        return Div(F('arcsin', Div(Sub(Mul(Z(2 * m), x), Z(b)), potenz(Z(disk), Z(0.5)))), potenz(Z(m), Z(0.5)));
      }
      const wa = potenz(Z(a), Z(0.5));
      return Div(F('ln', F('abs', Add(Add(Mul(Mul(Z(2), wa), Pow(q, Z(0.5))), Mul(Z(2 * a), x)), Z(b)))), wa);
    }

    // ∫ g(u(x))·u'(x) dx = G(u(x))
    function substitution(xf, v, tiefe) {
      const uv = new Var(U);
      for (let i = 0; i < xf.length; i++) {
        const f = xf[i];
        const kand = [];   // [innen, außen]
        if (!f.exp.enthaelt(v)) {
          kand.push([f.basis, hochF(uv, f.exp)]);
          if (f.basis instanceof Fn) kand.push([f.basis.a, hochF(new Fn(f.basis.name, uv), f.exp)]);
        } else if (!f.basis.enthaelt(v)) kand.push([f.exp, Pow(f.basis, uv)]);

        for (const [innen, aussen] of kand) {
          if (innen instanceof Var || (xf.length === 1 && linear(innen, v))) continue;
          const rest = xf.slice();
          rest.splice(i, 1);
          const du = ableiten(innen, v);
          if (du.istZahl(0)) continue;
          const verh = vereinfache(Div(baue(1, rest), du));
          if (verh.enthaelt(v)) continue;
          if (!ok(verh.wert(0))) continue;
          const g = I(vereinfache(aussen), U, tiefe + 1);
          if (g === null) continue;
          return Mul(verh, ersetze(g, U, innen));
        }
      }
      return null;
    }

    // ∫ u·v' = u·v − ∫ u'·v
    function partiell(xf, v, tiefe) {
      if (tiefe > 8) return null;
      let ui = -1;
      const logArt = ['ln', 'log', 'arctan', 'arcsin', 'arccos'];
      for (let i = 0; i < xf.length && ui < 0; i++) {
        const fn = xf[i].basis, ez = xf[i].exp;
        if (fn instanceof Fn && ez instanceof Zahl && ez.w >= 1 && ez.w === Math.floor(ez.w) && logArt.indexOf(fn.name) >= 0 &&
          (xf.length > 1 || ez.w > 1))
          ui = i;
      }
      for (let i = 0; i < xf.length && ui < 0; i++) {
        const ez = xf[i].exp;
        if (xf.length > 1 && ez instanceof Zahl && ez.w >= 1 && ez.w <= 10 && ez.w === Math.floor(ez.w) && linear(xf[i].basis, v))
          ui = i;
      }
      if (ui < 0) return null;
      const u = hochF(xf[ui].basis, xf[ui].exp);
      const rest = xf.slice();
      rest.splice(ui, 1);
      const dv = baue(1, rest);
      let vv = I(dv, v, tiefe + 1);
      if (vv === null) return null;
      vv = vereinfache(vv);
      const innen = I(vereinfache(Mul(ableiten(u, v), vv)), v, tiefe + 1);
      if (innen === null) return null;
      return Sub(Mul(u, vv), innen);
    }

    // ---------- Ausmultiplizieren ----------

    function ausmultiplizieren(e) {
      if (e instanceof Neg) return new Neg(ausmultiplizieren(e.a));
      if (!(e instanceof Bin)) return e;
      switch (e.op) {
        case '+': case '-':
          return new Bin(e.op, ausmultiplizieren(e.a), ausmultiplizieren(e.b));
        case '*': {
          const a = ausmultiplizieren(e.a), c = ausmultiplizieren(e.b);
          const ta = summanden(a), tc = summanden(c);
          if (ta.length === 1 && tc.length === 1) return Mul(a, c);
          let r = null;
          for (const x of ta) for (const y of tc) r = r === null ? Mul(x, y) : Add(r, Mul(x, y));
          return r;
        }
        case '/': {
          const a = ausmultiplizieren(e.a);
          const ta = summanden(a);
          if (ta.length === 1) return Div(a, e.b);
          let r = null;
          for (const x of ta) r = r === null ? Div(x, e.b) : Add(r, Div(x, e.b));
          return r;
        }
        default: {
          const ez = e.b instanceof Zahl ? e.b : null;
          const a = ausmultiplizieren(e.a);
          if (!ez || ez.w < 2 || ez.w > 8 || ez.w !== Math.floor(ez.w) || summanden(a).length < 2) return Pow(a, e.b);
          let r = a;
          for (let i = 1; i < ez.w; i++) r = vereinfache(ausmultiplizieren(Mul(r, a)));
          return r;
        }
      }
    }

    function summanden(e) {
      if (e instanceof Bin && e.op === '+') return summanden(e.a).concat(summanden(e.b));
      if (e instanceof Bin && e.op === '-') return summanden(e.a).concat(summanden(e.b).map(t => new Neg(t)));
      if (e instanceof Neg) return summanden(e.a).map(t => new Neg(t));
      return [e];
    }

    return { vereinfache, ableiten, integrieren, ausmultiplizieren, ersetze, bruch, abbrechend };
  })();

  // ------------------------------------------------------------------
  // Numerik
  // ------------------------------------------------------------------

  const Numerik = (() => {
    function simpson(f, a, b) {
      const fa = f(a), fb = f(b), m = (a + b) / 2, fm = f(m);
      const s = (b - a) / 6 * (fa + 4 * fm + fb);
      return schritt(f, a, b, fa, fb, fm, s, 1e-12 * (1 + Math.abs(s)), 50);
    }

    function schritt(f, a, b, fa, fb, fm, s, eps, tiefe) {
      const m = (a + b) / 2, lm = (a + m) / 2, rm = (m + b) / 2;
      const flm = f(lm), frm = f(rm);
      const l = (m - a) / 6 * (fa + 4 * flm + fm), r = (b - m) / 6 * (fm + 4 * frm + fb);
      const d = l + r - s;
      if (tiefe <= 0 || Math.abs(d) <= 15 * eps) return l + r + d / 15;
      return schritt(f, a, m, fa, fm, flm, l, eps / 2, tiefe - 1) + schritt(f, m, b, fm, fb, frm, r, eps / 2, tiefe - 1);
    }

    const bogenlaenge = (f1, a, b) => simpson(x => { const d = f1.wert(x); return Math.sqrt(1 + d * d); }, Math.min(a, b), Math.max(a, b));
    const volumen = (f, a, b) => Math.PI * simpson(x => { const y = f.wert(x); return y * y; }, Math.min(a, b), Math.max(a, b));

    // Wert an x; behebbare Lücken (sin(x)/x bei 0) über die Nachbarn schließen
    function wertGlatt(f, x, h) {
      const y = f.wert(x);
      if (ok(y)) return y;
      const l = f.wert(x - h * 1e-4), r = f.wert(x + h * 1e-4);
      if (ok(l) && ok(r) && Math.abs(l - r) < 1e-4 * (1 + Math.abs(l))) return (l + r) / 2;
      return NaN;
    }

    function neu(l, x, h) {
      if (Math.abs(x) < 1e-12) x = 0;
      if (l.length === 0 || Math.abs(l[l.length - 1] - x) > h * 0.5) l.push(x);
    }

    function flaeche(f, stamm, a, b) {
      const e = { integral: 0, flaeche: 0, oben: 0, unten: 0, nullstellen: [], exakt: false, fehler: null };
      let vz = 1, lo = a, hi = b;
      if (a > b) { vz = -1; lo = b; hi = a; }
      if (lo === hi) return e;
      const N = 4000;
      const h = (hi - lo) / N;
      let max = 0;
      const ys = new Array(N + 1);
      for (let i = 0; i <= N; i++) {
        const x = lo + i * h;
        ys[i] = wertGlatt(f, x, h);
        if (!ok(ys[i])) {
          e.fehler = 'f(x) ist zwischen den Grenzen nicht überall definiert (z. B. bei x ≈ ' +
            Format.dezimal(x, 4) + '). Die Fläche lässt sich so nicht berechnen.';
          return e;
        }
        max = Math.max(max, Math.abs(ys[i]));
      }
      for (let i = 0; i < N; i++) {
        if (Math.sign(ys[i]) !== Math.sign(ys[i + 1]) && Math.abs(ys[i]) > 1e3 && Math.abs(ys[i + 1]) > 1e3) {
          e.fehler = 'f(x) hat zwischen den Grenzen eine Polstelle (bei x ≈ ' +
            Format.dezimal(lo + (i + 0.5) * h, 4) + '). Die Fläche ist dort nicht endlich.';
          return e;
        }
      }
      const eps = 1e-12 * (1 + max);
      for (let i = 0; i <= N; i++) {
        const x = lo + i * h;
        if (Math.abs(ys[i]) <= eps) {
          if (i > 0 && i < N) neu(e.nullstellen, x, h);
          continue;
        }
        if (i < N && Math.abs(ys[i + 1]) > eps && Math.sign(ys[i]) !== Math.sign(ys[i + 1])) {
          let l = x, r = x + h, fl = ys[i];
          for (let k = 0; k < 80; k++) {
            const m = (l + r) / 2, fm = wertGlatt(f, m, h);
            if (!ok(fm)) break;
            if (Math.sign(fm) === Math.sign(fl)) { l = m; fl = fm; } else r = m;
          }
          neu(e.nullstellen, (l + r) / 2, h);
        }
      }
      const grenzen = [lo].concat(e.nullstellen, [hi]);
      const fx = x => wertGlatt(f, x, h);
      let teil = (l, r) => simpson(fx, l, r);
      const gesamtNum = simpson(fx, lo, hi);
      if (stamm) {
        const fa = stamm.wert(lo), fb = stamm.wert(hi);
        if (ok(fa) && ok(fb) && Math.abs((fb - fa) - gesamtNum) <= 1e-6 * (1 + Math.abs(gesamtNum))) {
          if (grenzen.every(g => ok(stamm.wert(g)))) {
            e.exakt = true;
            teil = (l, r) => stamm.wert(r) - stamm.wert(l);
          }
        }
      }
      for (let i = 0; i + 1 < grenzen.length; i++) {
        const t = teil(grenzen[i], grenzen[i + 1]);
        e.integral += t;
        if (t > 0) e.oben += t; else e.unten -= t;
      }
      e.flaeche = e.oben + e.unten;
      e.integral *= vz;
      return e;
    }

    return { simpson, bogenlaenge, volumen, flaeche };
  })();

  // ------------------------------------------------------------------
  // Kurvendiskussion
  // ------------------------------------------------------------------

  const Analyse = (() => {
    const N = 2000;

    function neu(l, x, h) {
      if (Math.abs(x) < 1e-9 * Math.max(1, h)) x = 0;
      for (const v of l) if (Math.abs(v - x) < h * 0.5) return;
      l.push(x);
    }

    const num = (p, q) => p - q;

    function wechsel(f, a, b, nullen, pole) {
      const h = (b - a) / N;
      let x0 = a, y0 = f(a);
      if (ok(y0) && y0 === 0) neu(nullen, a, h);
      for (let i = 1; i <= N; i++) {
        const x1 = a + i * h, y1 = f(x1);
        if (ok(y1) && y1 === 0) neu(nullen, x1, h);
        else if (ok(y0) && ok(y1) && y0 !== 0 && Math.sign(y0) !== Math.sign(y1)) {
          let l = x0, r = x1, fl = y0;
          for (let k = 0; k < 200; k++) {
            const m = (l + r) / 2;
            if (m <= l || m >= r) break;
            const fm = f(m);
            if (!ok(fm)) break;
            if (fm === 0) { l = r = m; break; }
            if (Math.sign(fm) === Math.sign(fl)) { l = m; fl = fm; } else r = m;
          }
          const z = (l + r) / 2, fz = f(z), grenze = Math.max(Math.abs(y0), Math.abs(y1));
          if (!ok(fz) || Math.abs(fz) > grenze) { if (pole) neu(pole, z, h); }
          else if (Math.abs(fz) <= 1e-7 * (1 + grenze)) neu(nullen, z, h);
        }
        x0 = x1; y0 = y1;
      }
      nullen.sort(num);
      if (pole) pole.sort(num);
    }

    function median(f, a, b) {
      const w = [];
      for (let i = 0; i <= 200; i++) {
        const y = f(a + (b - a) * i / 200);
        if (ok(y)) w.push(Math.abs(y));
      }
      if (w.length === 0) return 1;
      w.sort(num);
      return w[Math.floor(w.length / 2)];
    }

    // Wert mit überbrückten behebbaren Lücken (sin(x)/x bei 0)
    function glatt(e) {
      return x => {
        const y = e.wert(x);
        if (ok(y)) return y;
        const eps = 1e-7 * (1 + Math.abs(x)), l = e.wert(x - eps), r = e.wert(x + eps);
        return ok(l) && ok(r) && Math.abs(l - r) < 1e-4 * (1 + Math.abs(l)) ? (l + r) / 2 : NaN;
      };
    }

    function betrag(f, x) {
      const y = f(x);
      return ok(y) ? Math.abs(y) : Infinity;
    }

    function poleSuchen(f, a, b, med, pole) {
      const h = (b - a) / N;
      const y = new Array(N + 1);
      for (let i = 0; i <= N; i++) y[i] = f(a + i * h);
      for (let i = 1; i < N; i++) {
        const l = Math.abs(y[i - 1]), m = ok(y[i]) ? Math.abs(y[i]) : Infinity, r = Math.abs(y[i + 1]);
        if (!ok(y[i - 1]) || !ok(y[i + 1]) || !(m > l && m > r)) continue;
        if (ok(y[i]) && m < 1e3 * (1 + med)) continue;
        let lo = a + (i - 1) * h, hi = a + (i + 1) * h;
        for (let k = 0; k < 200 && hi - lo > 1e-15 * (1 + Math.abs(lo)); k++) {
          const m1 = lo + (hi - lo) / 3, m2 = hi - (hi - lo) / 3;
          if (betrag(f, m1) > betrag(f, m2)) hi = m2; else lo = m1;
        }
        const x = (lo + hi) / 2;
        if (betrag(f, x) > 1e8 * (1 + med) && betrag(f, x - 10 * h) < 1e8 * (1 + med)) neu(pole, x, h);
      }
      pole.sort(num);
    }

    function symmetrie(f) {
      let gerade = 0, ungerade = 0, n = 0;
      for (const x of [0.37, 0.81, 1.23, 1.9, 2.6, 3.3, 4.7, 6.1]) {
        const a = f.wert(x), b = f.wert(-x);
        if (!ok(a) || !ok(b)) continue;
        n++;
        const tol = 1e-9 * (1 + Math.abs(a));
        if (Math.abs(a - b) <= tol) gerade++;
        if (Math.abs(a + b) <= tol) ungerade++;
      }
      if (n < 3) return 'keine erkennbar';
      if (gerade === n && ungerade === n) return 'achsen- und punktsymmetrisch (f = 0)';
      if (gerade === n) return 'achsensymmetrisch zur y-Achse';
      if (ungerade === n) return 'punktsymmetrisch zum Ursprung';
      return 'keine (weder zur y-Achse noch zum Ursprung)';
    }

    function untersuche(f, f1, f2, a, b) {
      const e = { symmetrie: '', yAchse: NaN, nullstellen: [], extrema: [], wendepunkte: [], polstellen: [] };
      if (a > b) { const t = a; a = b; b = t; }
      const h = (b - a) / N;
      const fx = glatt(f), f1x = glatt(f1), f2x = glatt(f2);
      e.symmetrie = symmetrie(f);
      const y0 = fx(0);
      if (ok(y0)) e.yAchse = y0;

      wechsel(fx, a, b, e.nullstellen, e.polstellen);
      const mf = median(fx, a, b), mf1 = median(f1x, a, b);
      poleSuchen(fx, a, b, mf, e.polstellen);

      const krit = [];
      wechsel(f1x, a, b, krit, null);
      const d = Math.max(h * 0.05, 1e-7 * (1 + Math.abs(a) + Math.abs(b)));
      for (const x of krit) {
        const y = fx(x);
        if (!ok(y)) continue;
        const l = f1x(x - d), r = f1x(x + d);
        if (l > 0 && r < 0) e.extrema.push({ art: 'H', x, y });
        else if (l < 0 && r > 0) e.extrema.push({ art: 'T', x, y });
        else continue;
        if (Math.abs(y) <= 1e-9 * (1 + mf)) neu(e.nullstellen, x, h);
      }
      e.nullstellen.sort(num);

      const wende = [];
      wechsel(f2x, a, b, wende, null);
      for (const x of wende) {
        const y = fx(x);
        if (!ok(y)) continue;
        const sattel = Math.abs(f1x(x)) <= 1e-7 * (1 + mf1);
        e.wendepunkte.push({ art: sattel ? 'SP' : 'W', x, y });
      }
      return e;
    }

    function schnittpunkte(f, g, a, b) {
      if (a > b) { const t = a; a = b; b = t; }
      const d = new Bin('-', f, g);
      const d1 = Algebra.ableiten(d, 'x');
      const dw = x => d.wert(x), d1w = x => d1.wert(x);
      const xs = [];
      wechsel(dw, a, b, xs, []);
      const krit = [];
      wechsel(d1w, a, b, krit, null);
      const md = median(dw, a, b), h = (b - a) / N;
      for (const x of krit) {
        const y = d.wert(x);
        if (ok(y) && Math.abs(y) <= 1e-9 * (1 + md)) neu(xs, x, h);
      }
      xs.sort(num);
      const l = [];
      for (const x of xs) {
        const y = f.wert(x);
        if (ok(y)) l.push({ art: 'P', x, y });
      }
      return l;
    }

    return { untersuche, schnittpunkte, symmetrie };
  })();

  const Mathe = { FormelFehler, Zahl, Konst, Var, Neg, Bin, Fn, Parser, Format, Algebra, Numerik, Analyse };
  if (typeof module !== 'undefined' && module.exports) module.exports = Mathe;
  else global.Mathe = Mathe;
})(typeof window !== 'undefined' ? window : this);
