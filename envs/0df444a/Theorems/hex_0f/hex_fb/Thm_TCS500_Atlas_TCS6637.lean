-- Prove2me | Theorems.hex_0f.hex_fb.Thm_TCS500_Atlas_TCS6637
-- name    : TCS500.Atlas.TCS6637
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:52:02.398025+00:00
-- url     : https://prove2.me/theorems/0ffb44bc-eb7f-5bb9-9497-d4a8ffc11ea9
-- title:
--   Constant-colour polynomial-time colouring of 3-colourable graphs (TCS-6637)
-- statement:
--   Do there exist an absolute integer $C\geq3$ and a uniform randomized polynomial-time algorithm that, on every finite simple undirected graph promised to be $3$-colourable, outputs a proper colouring using at most $C$ colours with probability at least $2/3$? The same palette bound and finite program must work for all graph sizes. This card retains the explicitly adopted randomized version of the constant-palette problem.
--
--   The input is an explicit finite simple undirected graph $G=([n],E)$, with $n\geq1$, a unary size header and an adjacency matrix. There are no loops or parallel edges; isolated vertices count toward $n$. The binary input length $N$ is of order $n^2+1$. The promise asserts the existence of a proper colouring with at most three colours, but supplies no colouring or other witness.
--
--   A proper $k$-colouring is a function $c:[n]\to[k]$ with $c(u)\ne c(v)$ for every edge $\{u,v\}$. A successful output explicitly lists one binary colour index in $[C]$ for each vertex, in vertex order. The algorithm may instead output a failure symbol. A candidate can be checked against the palette bound and all edges in polynomial time; invalid candidates can be converted to failure. Successful runs must colour every vertex and leave no monochromatic edge.
--
--   Use one randomized multitape Turing machine $A$ and fixed positive integers $K,d$ such that every computation takes at most $K(N+1)^d$ bit operations on every graph and every random-bit sequence. All arithmetic precision, output and random-bit generation are included. The random bits are independent and fair, there are polynomially many of them in each run, and the machine has no advice or oracle. Deterministic algorithms are included. No correctness or success-probability requirement is imposed outside the three-colourability promise, but the time bound still applies.
--
--   For every promised graph, the probability of a valid $C$-colouring must be at least $2/3$, over the internal bits alone. This is a guarantee for each individual input, not an average over random graphs. The existentially chosen $C,K,d,A$ are fixed before the graph: $C$ cannot depend on $n$, degree, density or the particular input. The exponent and constants may depend on the selected palette bound because only one constant palette is required. Independent repetition can amplify the success probability after checking outputs; exact recognition of the three-colourability promise is not required.
--
--   There is no planarity, bounded-degree, expansion, forbidden-subgraph, random-input or supplied-decomposition assumption. A palette of six, one hundred or any other fixed integer could establish a positive answer. A number of colours growing with $n$, however slowly, does not satisfy the constant-palette requirement.
--
--   Give a complete mathematically correct proof checked in Lean of existence of at least one such constant $C$ and algorithm, or a proof in Lean that no such pair exists. A positive answer must verify all-input worst-case polynomial bit complexity and, for every promised graph, success probability at least $2/3$ with a proper colouring of the full graph using that one palette.
--
--   A negative answer must exclude every absolute $C\geq3$ and every uniform randomized polynomial-time algorithm with the stated guarantee. Unconditional NP-hardness of each three-versus-$C$ decision promise would give a complexity-theoretic obstruction, but deducing nonexistence of these randomized algorithms from it additionally requires $\mathrm{NP}\ne\mathrm{RP}$. An unproved separation or Label Cover hypothesis cannot be treated as established in an answer to this unconditional question. Hardness for five colours alone, fixed-point-logic inexpressibility, an algorithm with a growing palette, partial colouring, or a restricted input family does not settle the full target.
-- source:
--   TCS-6637, Constant-colour polynomial-time colouring of 3-colourable graphs, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6637. Ken-ichi Kawarabayashi; Mikkel Thorup; Hirotaka Yoneda Better coloring of 3-colorable graphs, Version 1, 1 June 2024; STOC 2024; introduction, combinatorial progress theorem and combined growing-palette bound. https://arxiv.org/abs/2406.00357v1. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/GraphTargets.lean (TCS500.Full.D.colourThree).

import Definitions.hex_56.hex_7b.Def_TCS500_D_Graphs

theorem TCS500.Atlas.TCS6637 :
    TCS500.Full.D.colourThree := by sorry
