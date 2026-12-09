-- Prove2me | Theorems.hex_34.hex_2f.Thm_Cycbp_MinOddWalk_rep_odd
-- name    : Cycbp.MinOddWalk.rep_odd
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:49:25.404967+00:00
-- url     : https://prove2.me/theorems/342fceeb-d8c2-54d5-bb50-b23f0806826b
-- title:
--   On a shortest odd walk, a repeated vertex recurs after an odd number of steps
-- statement:
--   Let $G$ be a simple graph on a vertex type $V$, let $x,y\in V$ and $L\in\mathbb N$. Let $u$ be a *shortest odd walk* from $x$ to $y$ of length $L$ (`MinOddWalk G x y L u`): $L$ is odd, $u:\mathbb N\to V$ (written $u_p=u(p)$) satisfies $u_0=x$, $u_L=y$ and $u_pu_{p+1}\in E(G)$ for all $p<L$, and every walk $u'_0,\dots,u'_{L'}$ of odd length $L'$ from $x$ to $y$ has $L\le L'$. If $p<q\le L$ and $u_p=u_q$, then
--
--   $$q-p \text{ is odd}.$$
--
--   **Role.** Together with the companion statement that all repeated pairs of a shortest odd walk have the same position sum, this shows that a shortest odd walk has the "fold" shape (repetitions only at positions mirror-symmetric about one edge). That shape is the starting point of the even-case upper bound of Theorem 1.2 of Fabian, Morris and Szabó for non-bipartite graphs; these lemmas play the role of the argument for the structure of shortest odd walks in the paper (its Claim 6.7) in the Lean proof.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_9f.hex_62.Def_FMS1_Even_Upper_NonBip_Fold

namespace Cycbp

universe u

theorem MinOddWalk.rep_odd {V : Type u} {G : SimpleGraph V} {x y : V} {L : ℕ} {u : ℕ → V}
    (h : MinOddWalk G x y L u) {p q : ℕ} (hpq : p < q) (hq : q ≤ L) (he : u p = u q) :
    Odd (q - p) := by sorry

end Cycbp
