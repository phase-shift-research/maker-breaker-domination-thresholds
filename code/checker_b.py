import argparse
from functools import lru_cache
from itertools import combinations
from math import inf


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def subsets(mask, size):
    if size == 0:
        yield 0
    elif size == mask.bit_count():
        yield mask
    else:
        for group in combinations(bits(mask), size):
            yield sum(group)


def graph(n, edges):
    g = [0] * n
    for u, v in edges:
        g[u] |= 1 << v
        g[v] |= 1 << u
    return tuple(g)


def staller_wins(g, a, b):
    # If S cannot win immediately and D takes the rest, D wins.
    if a + b >= len(g):
        return any(row.bit_count() + 1 <= b for row in g)

    # A live target is a closed neighbourhood untouched by D, with S's
    # vertices removed. Completing a larger target also completes any
    # contained target, so only inclusion-minimal targets matter.
    def minimal(edges):
        kept = []
        for e in sorted(set(edges), key=int.bit_count):
            if not any(t & e == t for t in kept):
                kept.append(e)
        return tuple(sorted(kept))

    def union(edges):
        mask = 0
        for e in edges:
            mask |= e
        return mask

    # With fixed turn sizes, claiming extra vertices cannot hurt the
    # mover: simulate the original play, replacing any already-owned
    # choice by a free vertex. Thus either player can prefer relevant
    # vertices to fillers, which never occur in any remaining target.
    # "left" counts ALL free vertices, including fillers.
    @lru_cache(maxsize=300000)
    def play(edges, left):
        if not edges:
            return False
        if any(e.bit_count() <= b for e in edges):
            return True  # S can finish this target immediately.

        # Count all remaining S picks, including a possible short turn.
        cycles, tail = divmod(left, a + b)
        budget = cycles * b + min(tail, b)
        edges = tuple(e for e in edges if e.bit_count() <= budget)
        if not edges:  # Even unopposed, S cannot finish any target.
            return False

        free = union(edges)
        for move in subsets(free, b):
            after = minimal(e & ~move for e in edges)
            if not defend(after, left - b, a):
                return True  # S needs just one winning move.
        return False

    @lru_cache(maxsize=300000)
    def defend(edges, left, picks):
        # True means D can win. Partial D turns may be played in any
        # order, as S cannot intervene until all picks have been made.
        if not edges or len(edges) <= picks:
            return True  # One pick per surviving target suffices.
        if not picks:
            return not play(edges, left)

        threat = min(edges, key=int.bit_count)
        if threat.bit_count() <= b:
            # D must hit this target now, or S takes it next turn.
            # Any successful D move can put that pick first.
            choices = threat
        else:
            if left <= picks + b:
                return True  # S has at most one turn and no target fits.
            choices = union(edges)

        # A vertex hitting a superset of the same live targets is at
        # least as good for D. After either choice, surviving targets
        # see exactly the same free vertices on their own support.
        seen = []
        for bit in bits(choices):
            rest = tuple(e for e in edges if not e & bit)
            if any(previous.issubset(rest) for previous in seen):
                continue
            seen.append(set(rest))
            if defend(rest, left - 1, picks - 1):
                return True
        return False

    start = minimal(row | (1 << i) for i, row in enumerate(g))
    result = play(start, len(g))
    play.cache_clear()
    defend.cache_clear()
    return result


def a_prime(g, b):
    for a in range(1, len(g) + 1):
        if not staller_wins(g, a, b):
            return a
    return inf


def b_prime(g, a):
    for b in range(1, len(g) + 1):
        if staller_wins(g, a, b):
            return b
    return inf


def tree_cliques(b, delta):
    edges = []
    end = b + b * delta
    for i in range(b):
        for j in range(delta):
            x = b + i * delta + j
            edges.append((i, x))
            for k in range(b - 1):
                y = end + (j * (b - 1) + k) * b + i
                edges.append((x, y))
    for first in range(end, end + delta * (b - 1) * b, b):
        edges.extend(combinations(range(first, first + b), 2))
    return graph(end + delta * (b - 1) * b, edges)


def grid(n):
    edges = []
    for v in range(3 * n):
        if v % n:
            edges.append((v - 1, v))
        if v >= n:
            edges.append((v - n, v))
    return graph(3 * n, edges)


def connected(g):
    seen = todo = 1
    while todo:
        v = todo & -todo
        todo ^= v
        new = g[v.bit_length() - 1] & ~seen
        seen |= new
        todo |= new
    return seen == (1 << len(g)) - 1


def isomorphic(g, h, colors, other):
    # Each bucket has a common multiset of colors. Try every bijection
    # preserving these colors and adjacency to all earlier vertices.
    n = len(g)
    domains = {}
    for i, color in enumerate(other):
        domains[color] = domains.get(color, 0) | (1 << i)
    order = sorted(range(n), key=lambda i: domains[colors[i]].bit_count())
    mapped = [0] * n

    def match(k, used):
        if k == n:
            return True
        v = order[k]
        choices = domains[colors[v]] & ~used
        for j in range(k):
            row = h[mapped[j]]
            choices &= row if g[v] & (1 << order[j]) else ~row
            if not choices:
                return False
        for bit in bits(choices):
            mapped[k] = bit.bit_length() - 1
            if match(k + 1, used | bit):
                return True
        return False

    return match(0, 0)


def extend(parents, n):
    # Delete any minimum-degree vertex to get a parent. It can be
    # disconnected, so keep disconnected representatives too.
    buckets = {}
    for parent in parents:
        degree = tuple(map(int.bit_count, parent))
        low = min(degree, default=0)
        top = 1 << (n - 1)
        for mask in range(top):
            d = mask.bit_count()
            if d > low + 1:
                continue  # An old minimum degree increases by at most one.
            if d == low + 1 and any(
                degree[i] == low and not mask & (1 << i)
                for i in range(n - 1)
            ):
                continue  # Every old minimum must increase in this case.

            g = tuple(row | top if mask & (1 << i) else row
                      for i, row in enumerate(parent)) + (mask,)
            # Pack neighbour degree counts in four-bit fields (n <= 9).
            # Colors only select candidates for the exact isomorphism test.
            weights = [1 << (4 * row.bit_count()) for row in g]
            colors = tuple(
                (row.bit_count() << 36)
                + sum(weights[u.bit_length() - 1] for u in bits(row))
                for row in g
            )
            key = tuple(sorted(colors))
            bucket = buckets.setdefault(key, [])
            if any(isomorphic(g, h, colors, other) for h, other in bucket):
                continue
            bucket.append((g, colors))
            yield g


def check1():
    counts = (1, 1, 2, 6, 21, 112, 853, 11117, 261080)
    parents = [()]
    ok = True
    for n, expected in enumerate(counts, 1):
        total = checked = failures = 0
        children = []
        for g in extend(parents, n):
            if n < 9:
                children.append(g)
            if not connected(g):
                continue
            total += 1
            degrees = list(map(int.bit_count, g))
            if min(degrees) < 2:
                continue
            checked += 1
            delta = max(degrees)
            # One more D pick cannot hurt D (same simulation as above).
            # The threshold is >= 2*delta iff S wins at 2*delta - 1.
            if staller_wins(g, 2 * delta - 1, 2):
                failures += 1
                print(f"1 counterexample n={n} Delta={delta} rows={g}",
                      flush=True)
        parents = children
        good = total == expected and not failures
        print(f"1 n={n} connected={total} expected={expected} "
              f"checked={checked} counterexamples={failures} "
              f"{'PASS' if good else 'FAIL'}", flush=True)
        ok &= good
    return ok


def check2():
    ok = True
    for b, delta in [(2, 2), (2, 3), (2, 4)]:
        value = a_prime(tree_cliques(b, delta), b)
        good = value == b * delta
        print(f"2 b={b} Delta={delta} a'={value} expected={b * delta} "
              f"{'PASS' if good else 'FAIL'}", flush=True)
        ok &= good
    return ok


def check3():
    ok = True
    for n, expected in enumerate(zip((inf, 2, 3, 4, 4, 4),
                                     (2, 3, 2, 2, 2, 2)), 1):
        g = grid(n)
        result = a_prime(g, 2), b_prime(g, 2)
        good = result == expected
        print(f"3 P3 x P{n} (a'_2, b'_2)={result} expected={expected} "
              f"{'PASS' if good else 'FAIL'}", flush=True)
        ok &= good
    return ok


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--only", type=int, choices=(1, 2, 3))
    only = parser.parse_args().only
    ok = True
    for i, check in enumerate((check1, check2, check3), 1):
        if only is None or only == i:
            ok &= check()
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
