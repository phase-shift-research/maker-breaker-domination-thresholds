"""Negative control: the solver must give different values for near-identical graphs."""
from checker_b import a_prime, graph


def cycle(n, shift=0):
    return [(shift + i, shift + (i + 1) % n) for i in range(n)]


cases = [("C9", graph(9, cycle(9)), 3), ("C10", graph(10, cycle(10)), 4),
         ("2C4", graph(8, cycle(4) + cycle(4, 4)), 4)]
ok = True
for name, g, expected in cases:
    value = a_prime(g, 2)
    print(f"{name} a'_2={value} expected={expected} {'PASS' if value == expected else 'FAIL'}")
    ok &= value == expected
raise SystemExit(0 if ok else 1)
