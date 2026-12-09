-- Prove2me | Theorems.hex_19.hex_44.Thm_Cycbp_RepSumAux_rep_sum_lt
-- name    : Cycbp.RepSumAux.rep_sum_lt
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:49:38.984098+00:00
-- url     : https://prove2.me/theorems/1944267d-8843-5188-bee7-d7aa2b3ae73d
-- title:
--   Repeated pairs on a shortest odd walk have equal position sums (case $p<p'$)
-- statement:
--   Let $G$ be a simple graph on a vertex type $V$, let $x,y\in V$ and $L\in\mathbb N$. Let $u$ be a *shortest odd walk* from $x$ to $y$ of length $L$ (`MinOddWalk G x y L u`): $L$ is odd, $u:\mathbb N\to V$ (written $u_p=u(p)$) satisfies $u_0=x$, $u_L=y$ and $u_pu_{p+1}\in E(G)$ for all $p<L$, and every walk $u'_0,\dots,u'_{L'}$ of odd length $L'$ from $x$ to $y$ has $L\le L'$. Suppose that $p,q,p',q'\in\mathbb N$ satisfy
--
--   1. $p<q\le L$ and $u_p=u_q$;
--   2. $p'<q'\le L$ and $u_{p'}=u_{q'}$;
--   3. $p<p'$.
--
--   Then
--
--   $$p+q=p'+q'.$$
--
--   **Role.** This is the main case of the statement that all repeated pairs of a shortest odd walk have the same position sum (the general statement follows by symmetry and from the fact that repeated vertices recur after an odd number of steps). It serves to show that a shortest odd walk is a fold walk, the starting point of the even-case upper bound of Theorem 1.2 of Fabian, Morris and Szabó for non-bipartite graphs.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_cc.hex_fd.Def_FMS1_Even_Upper_NonBip_RepSum

namespace Cycbp

universe u

namespace RepSumAux

variable {V : Type u}

theorem rep_sum_lt {G : SimpleGraph V} {x y : V} {L : ℕ} {u : ℕ → V}
    (h : MinOddWalk G x y L u) {p q p' q' : ℕ} (hpq : p < q) (hq : q ≤ L) (he : u p = u q)
    (hpq' : p' < q') (hq' : q' ≤ L) (he' : u p' = u q') (hpp : p < p') : p + q = p' + q' := by sorry

end RepSumAux

end Cycbp
