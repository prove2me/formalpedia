-- Prove2me | Theorems.hex_40.hex_59.Thm_Cycbp_MinOddWalk_rep_sum
-- name    : Cycbp.MinOddWalk.rep_sum
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:49:59.876987+00:00
-- url     : https://prove2.me/theorems/4059295a-9c3a-5b49-b6bc-84281734838f
-- title:
--   All repeated pairs on a shortest odd walk have the same position sum
-- statement:
--   Let $G$ be a simple graph on a vertex type $V$, let $x,y\in V$ and $L\in\mathbb N$. Let $u$ be a *shortest odd walk* from $x$ to $y$ of length $L$ (`MinOddWalk G x y L u`): $L$ is odd, $u:\mathbb N\to V$ (written $u_p=u(p)$) satisfies $u_0=x$, $u_L=y$ and $u_pu_{p+1}\in E(G)$ for all $p<L$, and every walk $u'_0,\dots,u'_{L'}$ of odd length $L'$ from $x$ to $y$ has $L\le L'$. Suppose that $p,q,p',q'\in\mathbb N$ satisfy $p<q\le L$ with $u_p=u_q$, and $p'<q'\le L$ with $u_{p'}=u_{q'}$. Then
--
--   $$p+q=p'+q'.$$
--
--   In other words, all repetitions on a shortest odd walk are mirror images of each other about a single centre.
--
--   **Role.** Combined with the fact that a repeated vertex recurs after an odd number of steps, this shows that a shortest odd walk is a *fold walk*: its repetitions occur only at positions $p<q$ with $p+q=2c+1$ for one fixed $c$. In the Lean proof this pairwise argument plays the role of the structural claim on shortest odd walks in the paper (its Claim 6.7), used for the even-case upper bound of Theorem 1.2 of Fabian, Morris and Szabó for non-bipartite graphs.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_cc.hex_fd.Def_FMS1_Even_Upper_NonBip_RepSum

namespace Cycbp

universe u

namespace RepSumAux

variable {V : Type u}

end RepSumAux

open RepSumAux in
theorem MinOddWalk.rep_sum {V : Type u} {G : SimpleGraph V} {x y : V} {L : ℕ} {u : ℕ → V}
    (h : MinOddWalk G x y L u) {p q p' q' : ℕ} (hpq : p < q) (hq : q ≤ L) (he : u p = u q)
    (hpq' : p' < q') (hq' : q' ≤ L) (he' : u p' = u q') : p + q = p' + q' := by sorry

end Cycbp
