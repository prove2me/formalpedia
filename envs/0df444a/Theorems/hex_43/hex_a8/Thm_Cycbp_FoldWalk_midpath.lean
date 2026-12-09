-- Prove2me | Theorems.hex_43.hex_a8.Thm_Cycbp_FoldWalk_midpath
-- name    : Cycbp.FoldWalk.midpath
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:10:49.702932+00:00
-- url     : https://prove2.me/theorems/43a816e3-2fe9-5101-800c-3fbfc47d9338
-- title:
--   An even-vertex path of $G_1$ joining the ends of a long odd fold walk
-- statement:
--   Let $k\ge 4$ be even. Let $G$ be a simple graph on a vertex type $V$, and $L,c\in\mathbb N$. Let $u$ be a *fold walk* of length $L$ with fold index $c$ (`FoldWalk G u L c`): a map $u:\mathbb N\to V$, written $u_p=u(p)$, such that $u_pu_{p+1}$ is an edge of $G$ for every $p<L$, and such that repetitions occur only at positions symmetric about the fold edge $u_cu_{c+1}$, that is, whenever $0\le p<q\le L$ and $u_p=u_q$ we have $p+q=2c+1$. For $j\in\mathbb N$ write $G_j$ for the graph after $j$ rounds of the $C_k$-bootstrap process started at $G$ (`Cycbp.proc k G j`): $G_0=G$, and $G_{j+1}$ consists of the edges of $G_j$ together with every pair $xy$, $x\neq y$, such that $G_j$ contains a path on exactly $k$ vertices from $x$ to $y$ (so that adding $xy$ completes a copy of $C_k$). Assume
--
--   1. $L$ is odd and $c<L\le 2c+1$;
--   2. $u_0\neq u_L$;
--   3. $4(k-1)^2\le L$.
--
--   Then there exist $m\in\mathbb N$ and $f:\mathbb N\to V$ such that $f(0),\dots,f(m-1)$ is a path of $G_1$ on $m$ pairwise distinct vertices from $f(0)=u_0$ to $f(m-1)=u_L$ (`IsPathFn`), and
--
--   $$m \text{ is even},\qquad 2(k-1)\le m,\qquad (k-1)(m-1)\le L-1+2(k-1)^2.$$
--
--   **Role.** This gives the odd path of $G_1$ (it has $m-1$ edges, an odd number) from which the mid-length case of the even-case upper bound for non-bipartite graphs follows; it plays the role of the path construction in the proof of Claim 6.9 of the paper in the Lean proof of Theorem 1.2 of Fabian, Morris and Szabó.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_64.hex_f2.Def_FMS1_Even_Upper_NonBip_MidPath

namespace Cycbp

universe u

namespace MidPathAux

variable {V : Type u} {G : SimpleGraph V}

end MidPathAux

open MidPathAux in
theorem FoldWalk.midpath {V : Type u} {G : SimpleGraph V} {k : ℕ} (hk : 4 ≤ k) (heven : Even k)
    {u : ℕ → V} {L c : ℕ} (hf : FoldWalk G u L c) (hodd : Odd L) (hcL : c < L) (hL : L ≤ 2 * c + 1)
    (hne : u 0 ≠ u L) (hlarge : 4 * (k - 1) ^ 2 ≤ L) :
    ∃ (m : ℕ) (f : ℕ → V), IsPathFn (proc k G 1) m f (u 0) (u L) ∧ Even m ∧ 2 * (k - 1) ≤ m ∧
      (k - 1) * (m - 1) ≤ L - 1 + 2 * (k - 1) ^ 2 := by sorry

end Cycbp
