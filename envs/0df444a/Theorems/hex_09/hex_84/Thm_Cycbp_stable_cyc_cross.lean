-- Prove2me | Theorems.hex_09.hex_84.Thm_Cycbp_stable_cyc_cross
-- name    : Cycbp.stable_cyc_cross
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:09:00.658894+00:00
-- url     : https://prove2.me/theorems/0984e5fe-de02-5f85-9626-51c5c2175d14
-- title:
--   In a $C_k$-stable graph the two parity classes of a $k$-cycle are completely joined (even $k$)
-- statement:
--   Let $k\ge 4$ be even and let $S$ be a graph on a vertex set $V$. A graph $S$ is *$C_k$-stable* if one round of the $C_k$-bootstrap process adds nothing, i.e. every pair $x\ne y$ joined by a path on exactly $k$ vertices of $S$ is already an edge of $S$. Assume $S$ is $C_k$-stable, and $c:\{0,\dots,k-1\}\to V$ be injective, and read its indices modulo $k$: for $j\in\mathbb Z$ write $c_j=c(j \bmod k)$. Assume $c$ is a $k$-cycle of the graph, i.e. $c_j$ is adjacent to $c_{j+1}$ for every $j\in\mathbb Z$. A vertex is *off the cycle* if it is not of the form $c_j$.
--
--   Suppose some vertex $x$ off the cycle is adjacent in $S$ to a cycle vertex $c_a$, $a\in\mathbb Z$. Then for all $i,j\in\mathbb Z$ with $i-j$ odd,
--
--   $$
--   c_i\sim c_j \quad\text{in } S .
--   $$
--
--   It is one step of the structure analysis of stable graphs for even $k$ (the argument of Lemma 3.5 of Fabian, Morris and Szabó): a connected $C_k$-stable graph with a $k$-cycle on at least $k+1$ vertices contains a spanning complete bipartite graph with both sides of size at least $k/2$, and becomes complete as soon as one side contains an edge. This feeds the even-$k$ upper bound of Theorem 1.2.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_25.hex_4d.Def_Cycbp_CyclePend
import Mathlib.Tactic.LinearCombination

namespace Cycbp

universe u

theorem stable_cyc_cross {V : Type u} {k : ℕ} (hk : 0 < k) (hk4 : 4 ≤ k) (heven : Even k)
    {S : SimpleGraph V} (hst : step k S = S) {c : Fin k → V} (hc : Function.Injective c)
    (hcyc : CycOf hk c S) {x : V} (hx : Off c x) {a : ℤ} (hxa : S.Adj x (cyc hk c a))
    {i j : ℤ} (hij : Odd (i - j)) : S.Adj (cyc hk c i) (cyc hk c j) := by sorry

end Cycbp
