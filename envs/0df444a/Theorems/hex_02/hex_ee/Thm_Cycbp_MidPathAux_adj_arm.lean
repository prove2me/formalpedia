-- Prove2me | Theorems.hex_02.hex_ee.Thm_Cycbp_MidPathAux_adj_arm
-- name    : Cycbp.MidPathAux.adj_arm
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:10:28.787729+00:00
-- url     : https://prove2.me/theorems/02eef1c3-5b83-560a-a4e3-39c83da32935
-- title:
--   Steps of length $1$ or $k-1$ inside one arm of a fold walk are edges of $G_1$
-- statement:
--   Let $k\ge 3$ and $b=k-1$. Let $G$ be a simple graph on a vertex type $V$, and $L,c\in\mathbb N$. Let $u$ be a *fold walk* of length $L$ with fold index $c$ (`FoldWalk G u L c`): a map $u:\mathbb N\to V$, written $u_p=u(p)$, such that $u_pu_{p+1}$ is an edge of $G$ for every $p<L$, and such that repetitions occur only at positions symmetric about the fold edge $u_cu_{c+1}$, that is, whenever $0\le p<q\le L$ and $u_p=u_q$ we have $p+q=2c+1$. For $j\in\mathbb N$ write $G_j$ for the graph after $j$ rounds of the $C_k$-bootstrap process started at $G$ (`Cycbp.proc k G j`): $G_0=G$, and $G_{j+1}$ consists of the edges of $G_j$ together with every pair $xy$, $x\neq y$, such that $G_j$ contains a path on exactly $k$ vertices from $x$ to $y$ (so that adding $xy$ completes a copy of $C_k$). Let $p,d\in\mathbb N$ with
--
--   1. $d=1$ or $d=b$;
--   2. $p+d\le L$;
--   3. the window $p,\dots,p+d$ lies within one arm: $p+d\le c$ or $c+1\le p$.
--
--   Then
--
--   $$u_p\,u_{p+d}\in E(G_1).$$
--
--   **Role.** This is an auxiliary step in the construction of an odd path of $G_1$ between the ends $u_0,u_L$ of a fold walk, which moves along each arm by steps of length $1$ or $k-1$. That path is used in the mid-length case of the even-case upper bound for non-bipartite graphs in the Lean proof of Theorem 1.2 of Fabian, Morris and Szabó.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_64.hex_f2.Def_FMS1_Even_Upper_NonBip_MidPath

namespace Cycbp

universe u

namespace MidPathAux

variable {V : Type u} {G : SimpleGraph V}

theorem adj_arm {k b : ℕ} (hk : 3 ≤ k) (hb : k - 1 = b) {u : ℕ → V} {L c : ℕ}
    (hf : FoldWalk G u L c) {p d : ℕ} (hd : d = 1 ∨ d = b) (hpL : p + d ≤ L)
    (harm : p + d ≤ c ∨ c + 1 ≤ p) : (proc k G 1).Adj (u p) (u (p + d)) := by sorry

end MidPathAux

end Cycbp
