"""Luraph v15.2 -> v15.0 maker-shape normalizer.

v15.2 builds VM closures in two steps. A method of the VM object, called once
per proto by the deserializer with the proto's fields as separate parameters,
returns a factory; the CLOSURE op calls that factory with (upvals, key1, key2):

    [k]=function(F, <proto fields...>) <pre0>
        return function(a, v, P, k) <pre1>
            return function(...) <VM body: dispatch loops> end
        end
    end

The v15.0 lifter expects one maker that receives (vmobj, proto table, upvals)
and stores the VM closure in a local. This rewrites each such method into

    [k]=function(F, <proto fields...>)
        local __P = {<fields>}
        local __f = function(...) return F.__MK<i>(F, __P, ...) end
        __PFAC[__f] = __P               -- harness: factory -> proto
        return __f
    end,
    __MK<i>=function(F, __P, __a1, __a2, __a3, __a4)
        local <fields> = __P[1], __P[2], ...
        <pre0>
        local a, v, P, k = __a1, __a2, __a3, __a4
        <pre1>
        local __L; __L = function(...) <VM body> end
        return __L
    end

The VM body text is copied verbatim, so every name it uses binds as before;
the factory's parameters arrive as __a1.. and are re-declared once under their
own names, so the harness captures them like any other maker local. The first
dispatch mode's entry is also hoisted into the `if mode==k then <loop> end`
shape the stepper expects (see _hoist_mode_entry).
`__PFAC` is a global the harness defines (weak-keyed); outside the harness the
rewritten script still runs if __PFAC exists.

usage: python normalize152.py <in.lua> <out.lua>   (exit 3: nothing to rewrite)
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
from obfuscators.luraph_v15 import vmmap  # noqa: E402


def _offsets(text):
    starts = [0]
    for i, ch in enumerate(text):
        if ch == "\n":
            starts.append(i + 1)
    return starts


def _span(starts, node):
    l1, c1, l2, c2 = vmmap.loc(node)
    return starts[l1] + c1, starts[l2] + c2


def _contains_dispatch(node, disp_ids):
    found = []

    def fn(n):
        if id(n) in disp_ids:
            found.append(n)
    vmmap.walk(node, fn)
    return bool(found)


def find_makers(root, disp_ids):
    """(table item, fn0, fn1, fn2) for every v15.2 two-level maker."""
    out = []

    def visit(n):
        if n.get("type") != "AstExprTable":
            return
        for it in n.get("items", []):
            f0 = it.get("value")
            if not isinstance(f0, dict) or f0.get("type") != "AstExprFunction" or len(f0["args"]) < 3:
                continue
            b0 = f0["body"]["body"]
            if not b0 or b0[-1]["type"] != "AstStatReturn" or len(b0[-1]["list"]) != 1:
                continue
            f1 = vmmap.unwrap_group(b0[-1]["list"][0])
            if f1.get("type") != "AstExprFunction" or f1.get("vararg"):
                continue
            b1 = f1["body"]["body"]
            if not b1 or b1[-1]["type"] != "AstStatReturn" or len(b1[-1]["list"]) != 1:
                continue
            f2 = vmmap.unwrap_group(b1[-1]["list"][0])
            if f2.get("type") != "AstExprFunction" or not f2.get("vararg") or f2["args"]:
                continue
            if not _contains_dispatch(f2, disp_ids):
                continue
            out.append((it, f0, f1, f2))

    vmmap.walk(root, visit)
    return out


def _pairs(st):
    """{target name: value text} of a plain `a,b=x,y` assignment, else None."""
    if st["type"] != "AstStatAssign" or len(st["vars"]) != len(st["values"]):
        return None
    out = {}
    for var, val in zip(st["vars"], st["values"]):
        if var["type"] != "AstExprLocal" or val["type"] != "AstExprLocal":
            return None
        out[var["local"]["name"]] = val["local"]["name"]
    return out


def _hoist_mode_entry(text, starts, f2, disp_ids):
    """v15.2 enters the first dispatch mode as

        if O==163 then R,Q,E,wu=u,v,P,O; <loop> else E,Q,R,wu=P,v,u,O end

    (both arms set the same values). The stepper wants every mode as
    `if wu==k then <loop> end` after the pc/mode setup, so emit

        R,Q,E,wu=u,v,P,O; if wu==163 then <loop> end

    -> [(start, end, replacement)] edits (absolute offsets)."""
    edits = []
    for st in f2["body"]["body"]:
        if st["type"] != "AstStatIf":
            continue
        tb = st["thenbody"]["body"]
        eb = st.get("elsebody")
        if len(tb) != 2 or tb[1]["type"] != "AstStatWhile" or id(tb[1]) not in disp_ids:
            continue
        if not eb or eb["type"] != "AstStatBlock" or len(eb["body"]) != 1:
            continue
        a, b = _pairs(tb[0]), _pairs(eb["body"][0])
        if not a or a != b:
            continue
        c = st["condition"]
        if c["type"] != "AstExprBinary" or c["op"] != "CompareEq":
            continue
        l, r = c["left"], c["right"]
        if l["type"] == "AstExprConstantNumber":
            l, r = r, l
        if l["type"] != "AstExprLocal" or r["type"] != "AstExprConstantNumber":
            continue
        mode = [k for k, v in a.items() if v == l["local"]["name"]]
        if not mode:
            continue
        assign = text[slice(*_span(starts, tb[0]))].rstrip("; ")
        loop = text[slice(*_span(starts, tb[1]))]
        const = text[slice(*_span(starts, r))]
        s, e = _span(starts, st)     # the span includes the closing `end`
        edits.append((s, e, "%s;if %s==%s then %s end;" % (assign, mode[0], const, loop)))
        break
    return edits


def normalize(text, root):
    disp_ids = {id(d["node"]) for d in vmmap.find_dispatchers(root)}
    makers = find_makers(root, disp_ids)
    if not makers:
        return None
    starts = _offsets(text)
    edits = []  # (start, end, replacement)
    for i, (_, f0, f1, f2) in enumerate(makers):
        a0 = [a["name"] for a in f0["args"]]
        self_name = a0[0]
        # visible proto fields: last occurrence of each repeated name wins
        fields = []
        for j, nm in enumerate(a0[1:], 1):
            if nm in a0[j + 1:]:
                continue
            fields.append(nm)
        a1 = [a["name"] for a in f1["args"]]
        b0, b1 = f0["body"]["body"], f1["body"]["body"]
        pre0 = ";".join(text[slice(*_span(starts, s))].rstrip("; ") for s in b0[:-1])
        pre1 = ";".join(text[slice(*_span(starts, s))].rstrip("; ") for s in b1[:-1])
        b2s, b2e = _span(starts, f2)
        body = text[b2s:b2e]                             # "function(...) ... end"
        for s, e, rep in sorted(_hoist_mode_entry(text, starts, f2, disp_ids), reverse=True):
            body = body[:s - b2s] + rep + body[e - b2s:]
        mk = "__MK%d" % i
        tmp = ["__a%d" % (k + 1) for k in range(len(a1))]
        new_f0 = ("function(%s) local __P={%s}; local __f=function(...) return %s.%s(%s,__P,...) end; "
                  "if __PFAC then __PFAC[__f]=__P end; return __f end"
                  % (",".join(a0), ",".join(fields), self_name, mk, self_name))
        # factory params arrive as __a1.. so each original name (a, v, P, k)
        # is declared exactly once in the maker (the harness captures it)
        parts = ["function(%s,__P%s)" % (self_name, "".join("," + a for a in tmp))]
        if fields:
            parts.append("local %s=%s;" % (",".join(fields),
                                           ",".join("__P[%d]" % (k + 1) for k in range(len(fields)))))
        if pre0:
            parts.append(pre0 + ";")
        if a1:
            parts.append("local %s=%s;" % (",".join(a1), ",".join(tmp)))
        if pre1:
            parts.append(pre1 + ";")
        parts.append("local __L;__L=%s;return __L end" % body)
        new_mk = " ".join(parts)
        s0, e0 = _span(starts, f0)
        edits.append((s0, e0, new_f0 + ",%s=%s" % (mk, new_mk)))
    for s, e, rep in sorted(edits, reverse=True):
        text = text[:s] + rep + text[e:]
    return text, len(makers)


def main():
    src, dst = sys.argv[1], sys.argv[2]
    with open(src, encoding="latin-1", newline="") as f:
        text = f.read()
    root = vmmap.load_ast(src)
    res = normalize(text, root)
    if res is None:
        print("[*] normalize152: no v15.2 two-level makers", file=sys.stderr)
        sys.exit(3)
    out, n = res
    with open(dst, "w", encoding="latin-1", newline="") as f:
        f.write(out)
    print("[*] normalize152: rewrote %d v15.2 closure maker(s)" % n, file=sys.stderr)


if __name__ == "__main__":
    main()
