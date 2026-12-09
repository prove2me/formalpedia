-- Prove2me | Theorems.hex_12.hex_8c.Thm_Cycbp_stable_bip
-- name    : Cycbp.stable_bip
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:09:36.891962+00:00
-- url     : https://prove2.me/theorems/128cfc8f-d428-50b2-bc1f-4d9b42f8be99
-- title:
--   A connected $C_k$-stable graph with a $k$-cycle contains a spanning complete bipartite graph (even $k$)
-- statement:
--   Let $k\ge 4$ be even and let $S$ be a connected graph on a finite vertex set $V$ with $|V|\ge k+1$. A graph $S$ is *$C_k$-stable* if one round of the $C_k$-bootstrap process adds nothing, i.e. every pair $x\ne y$ joined by a path on exactly $k$ vertices of $S$ is already an edge of $S$. Assume $S$ is $C_k$-stable, and assume $S$ contains a $k$-cycle: an injective map $c:\{0,\dots,k-1\}\to V$ such that, reading indices modulo $k$, $c_j$ is adjacent to $c_{j+1}$ for every $j\in\mathbb Z$.
--
--   Then there is a partition of $V$ into two sides, given by a map $s:V\to\{\text{true},\text{false}\}$, such that
--
--   1. any two distinct vertices $x,y$ with $s(x)\ne s(y)$ are adjacent in $S$, and
--   2. each side has at least $k/2$ vertices: for both values $b$,
--   $$
--   k\le 2\,\bigl|\{v\in V:\ s(v)=b\}\bigr| .
--   $$
--
--   It is one step of the structure analysis of stable graphs for even $k$ (the argument of Lemma 3.5 of Fabian, Morris and Szabó): a connected $C_k$-stable graph with a $k$-cycle on at least $k+1$ vertices contains a spanning complete bipartite graph with both sides of size at least $k/2$, and becomes complete as soon as one side contains an edge. This feeds the even-$k$ upper bound of Theorem 1.2.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_25.hex_4d.Def_Cycbp_CyclePend

namespace Cycbp

universe u

theorem stable_bip {V : Type u} [Fintype V] {k : ℕ} (hk : 0 < k) (hk4 : 4 ≤ k) (heven : Even k)
    {S : SimpleGraph V} (hst : step k S = S) (hconn : S.Connected)
    (hcard : k + 1 ≤ Fintype.card V) {c : Fin k → V} (hc : Function.Injective c)
    (hcyc : CycOf hk c S) :
    ∃ s : V → Bool, (∀ x y, x ≠ y → s x ≠ s y → S.Adj x y) ∧
      ∀ b : Bool, k ≤ 2 * (Finset.univ.filter (fun v => s v = b)).card := by sorry

end Cycbp
