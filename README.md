# Sharpness of the degree bound in Staller-first biased Maker–Breaker domination: minimum order and grids of width three

Kenji Sato（phase-shift-research (independent)） · X: [@ks_iq404](https://x.com/ks_iq404)

## Abstract

For every pair of integers $`\Delta\ge b\ge2`$, the least order of a finite simple connected graph $`G`$ with $`\delta(G)\ge b`$, $`\Delta(G)=\Delta`$, and $`a'_b(G)=b\Delta`$ is $`b(1+b\Delta)`$. This answers Problem 1 of Brešar, Bujtás, Dokyeesun, and Dravec affirmatively; the examples we construct have $`\delta(G)=b`$, and the case $`\delta(G)\ge b+1`$ is left open. We also determine $`a'_2`$ and $`b'_2`$ for every $`P_3\square P_n`$, settling Problem 2 for width three only. For $`n\ge4`$, four disjoint pairs at the corners give a lower bound matching the known upper bound $`a'_2\le4`$.

## 1. Definitions

Let $`G=(V,E)`$ be a finite simple graph. Its order is $`|V|`$, its minimum degree is $`\delta(G)`$, and its maximum degree is $`\Delta(G)`$. Write $`N(v)`$ for the open neighborhood of $`v`$ and $`N[v]=N(v)\cup\{v\}`$ for its closed neighborhood. For $`U\subseteq V`$, put

```math
N(U)=\bigcup_{v\in U}N(v),\qquad
N[U]=\bigcup_{v\in U}N[v].
```

A set $`R`$ dominates $`U`$ if $`U\subseteq N[R]`$. Equivalently, $`R`$ meets $`N[v]`$ for every $`v\in U`$.

In the Staller-first $`(a,b)`$-biased game, $`a,b`$ are positive integers. Staller (S) moves first, and the players alternate. S claims $`b`$ unclaimed vertices per turn and Dominator (D) claims $`a`$. If fewer vertices remain, the player takes them all. Each vertex can be claimed only once.

D wins when his vertices dominate $`V`$. S wins when she owns all of $`N[v]`$ for some $`v`$. These conditions are mutually exclusive. Once all vertices have been claimed, either D meets every closed neighborhood or S owns one in full. Thus the game has a winner. See [Brešar et al., §1, pp. 1–2](https://arxiv.org/pdf/2503.11871v3#page=2).

Let $`W'(G,a,b)`$ denote the winner under optimal play. Define

```math
\begin{aligned}
a'_b(G)&=\min\{a\ge1:W'(G,a,b)=D\},\\
b'_a(G)&=\min\{b\ge1:W'(G,a,b)=S\},
\end{aligned}
```

with $`\min\varnothing=\infty`$. Increasing a player's own bias preserves that player's win. Hence

```math
W'(G,a,b)=D
\iff a'_b(G)\le a
\iff b'_a(G)\ge b+1.
```

See [Brešar et al., §2, Observation 1(i)–(ii) and Proposition 2(ii),(iv), pp. 3–4](https://arxiv.org/pdf/2503.11871v3#page=3).

Whenever a strategy specifies fewer vertices than the player's quota, the player fills the move with arbitrary unclaimed vertices, taking all that remain if necessary.

## 2. A local domination lemma

**Lemma.** Suppose $`\delta(G)\ge b`$. If for every $`b`$-element set $`B\subseteq V`$ there exists a set $`R`$ such that

```math
R\subseteq V\setminus B,\qquad |R|\le a,\qquad N[B]\subseteq N[R],
\tag{1}
```

then $`a'_b(G)\le a`$.

**Proof.** Let $`T`$ and $`A`$ be the sets claimed so far by S and D, respectively. Initially and after every reply by D, maintain

```math
N[T]\subseteq N[A].
\tag{2}
```

This holds initially because both sets are empty.

Suppose D has yet to win just before an S move. For each undominated vertex $`v`$, we have $`N[v]\cap A=\varnothing`$. If $`N[v]`$ met $`T`$, then $`v\in N[T]\subseteq N[A]`$, a contradiction. Thus every vertex of $`N[v]`$ is unclaimed, and $`|N[v]|\ge b+1`$. S cannot complete any such neighborhood on this turn. Every other closed neighborhood already meets $`A`$. Moreover, at least $`b+1`$ vertices are free, so S claims exactly $`b`$ vertices.

Let $`B`$ be her move and choose $`R`$ as in (1). D claims the vertices of

```math
R_0=R\setminus(A\cup T\cup B).
```

To see why these suffice, take $`v\in N[B]\setminus N[A]`$. Just before S played $`B`$, all of $`N[v]`$ was free. By (1), $`N[v]`$ meets $`R`$, and $`R`$ avoids $`B`$. Thus $`N[v]`$ meets $`R_0`$. After D claims $`R_0`$ and fills his move, he dominates $`N[B]`$ as well as $`N[T]`$. This restores (2) with $`T\cup B`$ in place of $`T`$.

If D exhausts the board, he wins because S has completed no closed neighborhood. The game is finite, and the invariant rules out an S win on every turn. Hence D wins. $`\square`$

**Known degree bound.** If $`\delta(G)\ge b`$, then

```math
a'_b(G)\le b\Delta(G).
\tag{3}
```

**Proof.** For any $`b`$-element set $`B`$, put $`X=N[B]\setminus B`$. Each $`s\in B`$ has at most $`b-1`$ neighbors in $`B`$, so it has a neighbor in $`X`$. Thus $`X`$ dominates $`B\cup X=N[B]`$, and $`|X|\le\sum_{s\in B}d(s)\le b\Delta(G)`$. Apply the lemma. $`\square`$

Bound (3) is [Brešar et al., Proposition 3(iv), §3, p. 4](https://arxiv.org/pdf/2503.11871v3#page=4).

## 3. Minimum order for equality

**Theorem 1.** For every pair of integers $`\Delta\ge b\ge2`$, the minimum order of a finite simple connected graph $`G`$ satisfying

```math
\delta(G)\ge b,\qquad \Delta(G)=\Delta,\qquad a'_b(G)=b\Delta
```

is

```math
\boxed{b(1+b\Delta)}.
```

### 3.1. Lower bound

**Proof.** Suppose $`G`$ satisfies the hypotheses. By the contrapositive of the lemma with $`a=b\Delta-1`$, there is a $`b`$-element set $`B`$ such that no set of at most $`b\Delta-1`$ vertices outside $`B`$ dominates $`N[B]`$. Fix such a $`B`$ and put

```math
X=N[B]\setminus B,\qquad Y=V\setminus(B\cup X).
```

As in the proof of (3), $`X`$ dominates $`N[B]`$. Writing $`e(B,X)`$ for the number of edges between $`B`$ and $`X`$, we obtain

```math
b\Delta\le |X|\le e(B,X)
\le\sum_{s\in B}d(s)\le b\Delta.
```

Equality holds throughout. Every vertex of $`X`$ has exactly one neighbor in $`B`$, every vertex of $`B`$ has degree $`\Delta`$, and no edge has both ends in $`B`$. Writing $`B=\{s_1,\ldots,s_b\}`$, we therefore have

```math
X=\bigsqcup_{i=1}^{b}X_i,\qquad
X_i=N(s_i),\qquad |X_i|=\Delta.
```

We next show that $`X`$ is independent. If $`xx'`$ were an edge in $`X`$, then $`X\setminus\{x\}`$ would dominate $`x`$ through $`x'`$. It would still meet every $`X_i`$, since $`\Delta\ge2`$, and hence dominate $`B`$ as well. This contradicts the choice of $`B`$.

Now suppose distinct $`x,x'\in X`$ have a common neighbor $`y\in Y`$. The set

```math
R=(X\setminus\{x,x'\})\cup\{y\}
```

has size $`b\Delta-1`$ and dominates $`X`$. If $`x,x'`$ lie in different groups $`X_i`$, or if $`\Delta\ge3`$, then every group retains a vertex. In either case $`R`$ also dominates $`B`$, a contradiction.

The only remaining possibility is $`\Delta=b=2`$ with $`x,x'\in X_i`$ for the same $`i`$. The cycle

```math
s_i,x,y,x',s_i
```

uses both incident edges at each of its four vertices. It is therefore a connected component. Connectivity forces $`G=C_4`$, whereas $`|B|+|X|=6`$. This is impossible.

Consequently the sets $`N(x)\cap Y`$, $`x\in X`$, are pairwise disjoint. Each $`x`$ has exactly one neighbor in $`B`$ and none in $`X`$, so

```math
|N(x)\cap Y|=d(x)-1\ge b-1.
```

It follows that

```math
\begin{aligned}
|V|
&=|B|+|X|+|Y|\\
&\ge b+b\Delta+(b-1)b\Delta\\
&=b(1+b\Delta).
\end{aligned}
```

### 3.2. A construction attaining the bound

Write $`[q]=\{1,\ldots,q\}`$. Define $`H_{b,\Delta}`$ with vertices

```math
c_i\ (i\in[b]),\qquad
x_{ij}\ (i\in[b],\ j\in[\Delta]),\qquad
y_{ijk}\ (i\in[b],\ j\in[\Delta],\ k\in[b-1]).
```

Include precisely the following edges.

- Join $`c_i`$ to $`x_{ij}`$ for every $`i,j`$.
- Join $`x_{ij}`$ to $`y_{ijk}`$ for every $`i,j,k`$.
- For each fixed $`j,k`$, make $`\{y_{ijk}:i\in[b]\}`$ a clique.

Every vertex has a path to the center $`c_i`$ with its own index $`i`$, and each clique connects the branches of all centers. Thus the graph is connected. Its degrees are

```math
d(c_i)=\Delta,\qquad
d(x_{ij})=1+(b-1)=b,\qquad
d(y_{ijk})=1+(b-1)=b.
```

Its minimum and maximum degrees are $`b`$ and $`\Delta`$, respectively, and its order is

```math
b+b\Delta+b\Delta(b-1)=b(1+b\Delta).
```

S opens by claiming all $`b`$ centers. For each $`x_{ij}`$, the unclaimed part of its closed neighborhood is now

```math
F_{ij}=N[x_{ij}]\setminus\{c_i\}
=\{x_{ij}\}\cup\{y_{ijk}:k\in[b-1]\}.
```

These are $`b\Delta`$ pairwise disjoint sets of size $`b`$. If $`a\le b\Delta-1`$, D's first move misses some $`F_{ij}`$. The corresponding $`x_{ij}`$ is still undominated, so D has yet to win. S takes all of that $`F_{ij}`$ on her second turn and completes $`N[x_{ij}]`$. Hence $`a'_b(H_{b,\Delta})\ge b\Delta`$. Bound (3) gives the reverse inequality, proving the theorem. $`\square`$

### 3.3. Consequences and the role of connectivity

For fixed $`b\ge2`$, the minimum over all $`\Delta\ge b`$ is $`b(1+b^2)`$, attained at $`\Delta=b`$.

In particular, $`H_{2,2}=C_{10}`$. For each of the two values of $`j`$, the construction gives a path of length five between the centers, and the two paths are internally disjoint. Taking both centers leaves four disjoint pairs, so D cannot block all four with three vertices.

Connectivity enters the lower bound in the exceptional four-cycle case of §3.1. In the disjoint union $`2C_4`$, choose one vertex $`s`$ from each component for $`B`$. In either component the two neighbors of $`s`$ share the vertex opposite $`s`$. Replacing both neighbors by that vertex leaves $`s`$ undominated. Thus the replacement argument can fail for disconnected graphs.

## 4. Grids of width three

Let $`P_n`$ be the path on $`n`$ vertices. In $`G_n=P_3\square P_n`$, write the vertices as $`(r,j)`$ with $`1\le r\le3`$ and $`1\le j\le n`$. Two vertices are adjacent when they agree in one coordinate and differ by one in the other.

**Theorem 2.** The Staller-first thresholds of $`G_n`$ are

| $`n`$ | $`1`$ | $`2`$ | $`3`$ | $`n\ge4`$ |
|---|---:|---:|---:|---:|
| $`a'_2(G_n)`$ | $`\infty`$ | $`2`$ | $`3`$ | $`4`$ |
| $`b'_2(G_n)`$ | $`2`$ | $`3`$ | $`2`$ | $`2`$ |

### 4.1. Proof for $`a'_2`$

For grids with both side lengths at least two, we use the known bound $`a'_2\le4`$, stated in [Brešar et al., §6, p. 13, immediately before Proposition 18](https://arxiv.org/pdf/2503.11871v3#page=13).

**Case $`n\ge4`$.** S claims $`(2,1)`$ and $`(2,n)`$. The unclaimed parts of the four corner neighborhoods are

```math
\{(r,1),(r,2)\},\qquad
\{(r,n-1),(r,n)\}
\qquad(r=1,3).
```

Since $`n\ge4`$, these four pairs are pairwise disjoint. With at most three vertices, D misses a pair and leaves its corner undominated. S takes that pair on her next turn and wins. Thus $`a'_2(G_n)\ge4`$, matching the cited upper bound.

**Case $`n=3`$.** S claims $`(1,2)`$ and $`(2,1)`$. The unclaimed parts of the top-left, top-right, and bottom-left corner neighborhoods are, respectively,

```math
\{(1,1)\},\qquad
\{(1,3),(2,3)\},\qquad
\{(3,1),(3,2)\}.
```

These sets are pairwise disjoint. With at most two vertices, D misses one and leaves its corner undominated. S completes that neighborhood on her next turn. Thus $`a'_2(G_3)\ge3`$.

For the upper bound, write $`u,r,d,l`$ for the top, right, bottom, and left side midpoints, respectively, and $`o`$ for the center. The middle row $`\{l,o,r\}`$ and the middle column $`\{u,o,d\}`$ each dominate the grid. We exhibit a free dominating triple after every opening by S.

- If S leaves the middle row or the middle column free, D takes that entire line.
- If S avoids $`o`$ but meets both lines, she takes one of $`l,r`$ and one of $`u,d`$. By symmetry assume she takes $`u,l`$. D takes the top-left corner and $`r,d`$. The corner dominates $`u,l`$, and $`r,d`$ dominate the center and the other three corners.
- If S takes $`o`$ and a corner, assume the corner is the top-left one. D takes both bottom corners and $`u`$. The bottom corners dominate the bottom row and both lateral midpoints, while $`u`$ dominates the top row and the center.
- If S takes $`o`$ and a side midpoint, assume the midpoint is $`u`$. D takes both top corners and $`d`$. The corners dominate the top row and both lateral midpoints, while $`d`$ dominates the bottom row and the center.

In every case D wins on his first turn with three vertices. Hence $`a'_2(G_3)=3`$.

**Case $`n=2`$.** The middle row and the two pairs of diagonally opposite corners form three disjoint dominating pairs. Indeed, the middle row dominates both outer rows, and each diagonal pair covers both outer rows and the two middle vertices. S can meet at most two pairs on her first turn, so D can take a free dominating pair.

Conversely, if S takes the middle row, the unclaimed parts of the neighborhoods of the top-left and bottom-left corners are the top and bottom rows, respectively. With one vertex D misses one of these pairs, and S takes it on her next turn. Thus $`a'_2(G_2)=2`$.

**Case $`n=1`$.** Here $`G_1=P_3`$. S takes an endpoint and the middle vertex, completing the endpoint's closed neighborhood on her first turn. Hence $`a'_2(G_1)=\infty`$.

### 4.2. Proof for $`b'_2`$

First let $`b=1`$ and $`a=2`$. In each row pair columns $`1,2`$, then $`3,4`$, and so on, forming horizontal edges. If $`n`$ is odd, use the last column as a single vertical $`P_3`$. These pieces partition the grid.

Whenever S first plays in a piece, D claims all its remaining free vertices, at most two, and fills his move as necessary. Before S first touches a piece, it contains only free vertices and possibly earlier filler vertices of D. Each vertex $`v`$ of a piece $`P`$ has $`|N[v]\cap P|\ge2`$, so with her single vertex S cannot complete any closed neighborhood. After D replies, he owns every vertex of that piece except the one taken by S. The other endpoint of an edge dominates the edge, and any two vertices of $`P_3`$ dominate that path. Thus the piece is fully claimed and dominated. Its vertices stay dominated, and S can only play in a piece she has yet to touch. Finiteness gives D the win, so $`b'_2(G_n)\ge2`$.

For $`n=1,3`$ and $`n\ge4`$, §4.1 gives S a win at $`(a,b)=(2,2)`$. Hence $`b'_2(G_n)=2`$ in these cases. For $`n=2`$, D wins at $`(2,2)`$, but S can take a corner's entire closed neighborhood on her first turn with $`b=3`$. Therefore $`b'_2(G_2)=3`$. $`\square`$

## 5. Relation to prior work

Boštjan Brešar, Csilla Bujtás, Pakanun Dokyeesun, and Tanja Dravec, *Thresholds for the biased Maker-Breaker domination games*, appeared in *Discrete Mathematics & Theoretical Computer Science* **27:3**, article 19 (2025). All section, page, and result numbers below refer to [arXiv:2503.11871v3](https://arxiv.org/abs/2503.11871v3). See also the [journal version](https://doi.org/10.46298/dmtcs.15392).

- **Degree bound.** Proposition 3(iv) already gives $`a'_b(G)\le b\Delta(G)`$ when $`b\le\delta(G)`$. Its proof gives odd paths as sharp examples for $`b=1`$. Problem 1 asks about equality for $`2\le b\le\delta(G)`$. Theorem 1 supplies examples for every $`\Delta\ge b\ge2`$ and determines their minimum possible connected order. [§3, pp. 4–5](https://arxiv.org/pdf/2503.11871v3#page=4) · [§8, pp. 17–18](https://arxiv.org/pdf/2503.11871v3#page=18)
- **Local domination.** Theorem 8 already derives a game upper bound from local domination. The strategy in its proof only has to dominate $`N(B)`$ together with the vertices of $`B`$ of degree $`b`$, whereas our lemma asks for all of $`N[B]`$. The hypothesis of the lemma is therefore stronger, and the lemma is not an improvement of Theorem 8; we include its short proof because §3.1 uses this form. The invariant makes the entire closed neighborhood of each undominated vertex free before an S move. Section 3.1 counts the vertices forced by the failure to save even one vertex in a local reply. The earlier paper also gives $`\widetilde{\gamma}_2(C_n)=4`$ for $`n\ge10`$, where $`\widetilde{\gamma}_2`$ is its 2-local domination number. Section 3.2 gives the game lower bound for $`C_{10}`$ by a two-turn S strategy. [§4, pp. 7–9](https://arxiv.org/pdf/2503.11871v3#page=7)
- **Grids.** For both side lengths at least two, §6 already records $`a'_1=1`$, $`b'_a\le3`$ for $`a\ge1`$, and $`a'_2\le4`$. The last bound follows there from Theorem 8. For a side of length $`4k+1`$, Proposition 18 gives $`a'_2\ge3`$ and Corollary 19 gives $`b'_2=2`$. In particular, the latter covers $`G_{4k+1}`$ for $`k\ge1`$ after exchanging the factors. Theorem 2 matches the known upper bound for every $`n\ge4`$ and settles Problem 2 only for width three. [§6, pp. 12–14](https://arxiv.org/pdf/2503.11871v3#page=12) · [§8, Problem 2, p. 18](https://arxiv.org/pdf/2503.11871v3#page=18)

## 6. Computer checks

A separate Codex session wrote the exhaustive solver. It was given the construction, the claims to be tested, and the expected grid values, but not the proofs. The reported checks were as follows.

- **Connected graphs.** The solver generated all connected graphs up to isomorphism through order nine. The counts agreed with [OEIS A001349](https://oeis.org/A001349). Among the 205,797 graphs with minimum degree at least two, every graph satisfied $`a'_2(G)<2\Delta(G)`$. The enumeration stops below the minimum order ten for $`b=\Delta=2`$. See `results/small_graphs.log`.
- **Construction.** For $`(b,\Delta)=(2,2),(2,3),(2,4)`$, the solver found $`a'_b(H_{b,\Delta})=b\Delta`$. See `results/construction.log`.
- **Grids.** For $`n=1,\ldots,6`$, both thresholds of $`P_3\square P_n`$ agreed with Theorem 2. See `results/grids.log`.
- **Negative controls.** The results were $`a'_2(C_9)=3`$, $`a'_2(C_{10})=4`$, and $`a'_2(2C_4)=4`$, where $`2C_4`$ denotes two disjoint four-cycles. See `results/negative_control.log`.

### Reproduction

Use Python 3.10 or later with the standard library only (tested with 3.13.0). Run the following commands from the repository root. On an Intel i7-3770K the first check took about one minute.

```sh
python code/checker_b.py --only 1
```

```sh
python code/checker_b.py --only 2
```

```sh
python code/checker_b.py --only 3
```

```sh
python code/negative_control.py
```

Each program prints to standard output. The files in `results/` are saved outputs of earlier runs: `small_graphs.log` (`--only 1`), `construction.log` (`--only 2`), `grids.log` (`--only 3`), and `negative_control.log`.

To check that the released files are unchanged, run `sha256sum -c MANIFEST.sha256` from the repository root.

## 7. Limitations

The proofs have not been formalized or peer reviewed by humans. Public literature searches on 2026-12-31 (OpenAlex citations and full text, the arXiv API, and general web search) found no follow-up giving the same general construction, minimum-order theorem, or complete width-three table. Any assessment of novelty is limited to that search, which may have missed unindexed material.

The computer checks cover small cases only, use $`b=2`$ for the graph enumeration and the construction, and rely on a single solver that no second implementation has cross-checked; the solver was written by the same model family as the proofs. The minimum-order bound in general, attainment for all parameters including $`b\ge3`$, and the grid results for arbitrary lengths rest on the proofs. For $`n\ge4`$ the upper bound $`a'_2\le4`$ is quoted from the earlier paper (via its Theorem 8) and is not proved here.

## 8. Open question

For $`b\ge2`$, does there exist a finite simple connected graph $`G`$ with

```math
\delta(G)\ge b+1,\qquad a'_b(G)=b\Delta(G)?
```

In §3.2, each $`x_{ij}`$ has degree $`b`$. Taking its center leaves exactly $`b`$ vertices in its closed neighborhood. If the minimum degree is at least $`b+1`$, a closed neighborhood containing just one claimed center still has at least $`b+1`$ unclaimed vertices immediately after that opening. S cannot finish it in one more turn by the same argument. Equality under this stronger minimum-degree condition remains open here.

## AI Assistance Disclosure

OpenAI Codex (gpt-6.2-sol) wrote the proofs, the solver, and the first version of this text in separate sessions. Anthropic Claude (Sonnet 5.6) orchestrated the work, checked it, edited it, and wrote `code/negative_control.py`. Before release the package was audited by AI reviewers (Anthropic Claude Opus 5.6 and Google Gemini, gemini-4-neon-medium) in separate sessions. Earlier rounds led to corrections to formula rendering, notation, stated limitations, reproduction details, license metadata, and the description of prior work. No human has checked the proofs line by line.

## License

The code is licensed under MIT (`LICENSE`). The text and results are licensed under CC BY 4.0 (`LICENSE-DATA.txt`).
