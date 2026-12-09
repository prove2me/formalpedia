-- Prove2me | Theorems.hex_00.hex_c0.Thm_Cycbp_nbr_push
-- name    : Cycbp.nbr_push
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:08:11.466014+00:00
-- url     : https://prove2.me/theorems/00c02a26-1978-53f4-88fc-05ae097ad511
-- title:
--   An off-cycle neighbour of a cycle neighbour gets a cycle edge after one round
-- statement:
--   Let $k\ge 4$, let $S$ be a graph on a vertex set $V$, and $c:\{0,\dots,k-1\}\to V$ be injective, and read its indices modulo $k$: for $j\in\mathbb Z$ write $c_j=c(j \bmod k)$. Assume $c$ is a $k$-cycle of the graph, i.e. $c_j$ is adjacent to $c_{j+1}$ for every $j\in\mathbb Z$. A vertex is *off the cycle* if it is not of the form $c_j$.
--
--   Let $u,v$ be vertices off the cycle with $uv\in E(S)$, and let $j\in\mathbb Z$ with $v$ adjacent to $c_j$ in $S$. Then, after one round of the $C_k$-bootstrap process (`Cycbp.step k S`, where $x\ne y$ become adjacent if $S$ has a path on exactly $k$ vertices from $x$ to $y$),
--
--   $$
--   u \sim c_{j+k-3}.
--   $$
--
--   It is the inductive step of the lemma that, in a connected $C_k$-stable graph, every vertex off a $k$-cycle has a neighbour on the cycle, which is part of the structure analysis of stable graphs used for the even-$k$ upper bound of Theorem 1.2 of Fabian, Morris and Szabó.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_25.hex_4d.Def_Cycbp_CyclePend

namespace Cycbp

universe u

theorem nbr_push {V : Type u} {k : ℕ} (hk : 0 < k) (hk4 : 4 ≤ k) {S : SimpleGraph V}
    {c : Fin k → V} (hc : Function.Injective c) (hcyc : CycOf hk c S) {u v : V} (hu : Off c u)
    (hv : Off c v) (huv : S.Adj u v) {j : ℤ} (hvj : S.Adj v (cyc hk c j)) :
    (step k S).Adj u (cyc hk c (j + k - 3)) := by sorry

end Cycbp
