-- Prove2me | Theorems.hex_3b.hex_7a.Thm_Cycbp_adj_rE_nonbip
-- name    : Cycbp.adj_rE_nonbip
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:52:09.763347+00:00
-- url     : https://prove2.me/theorems/3b7a0856-dd82-5365-b8b0-4551692e9681
-- title:
--   Even $k$, non-bipartite graphs: every pair of vertices is adjacent at round $\lceil\log_{k-1}(2n+k^2-5k)\rceil$
-- statement:
--   Let $k\ge 4$ be even, and for $n\in\mathbb N$ let $r_E(n,k)=\lceil\log_{k-1}(2n+k^2-5k)\rceil$ (`Cycbp.rE n k`), defined as the least $\rho\in\mathbb N$ with $2n+k^2-5k\le (k-1)^\rho$ (`Nat.clog`), where $2n+k^2-5k$ is computed in $\mathbb N$ as $(2n+k^2)-5k$, truncated at $0$. For a graph $G$ write $G_i$ for the graph after $i$ rounds of the $C_k$-bootstrap process (`Cycbp.proc k G i`): $G_0=G$, and $G_{i+1}$ consists of the edges of $G_i$ together with every pair $xy$, $x\neq y$, joined by a path on exactly $k$ vertices in $G_i$. The running time $\tau_k(G)$ (`Cycbp.runTime k G`) is the least $i$ with $G_i=G_{i+1}$.
--
--   Then there is $N\in\mathbb N$ such that for every $n\ge N$, every finite vertex set $V$ and every simple graph $G$ on $V$ with
--
--   1. $k+1\le |V|\le n$;
--   2. $G$ connected;
--   3. $\tau_k(G)>0$ (that is, $G_1\neq G$);
--   4. $G$ not $2$-colourable (not bipartite),
--
--   any two distinct vertices $x\neq y$ of $V$ satisfy
--
--   $$x\,y\in E\bigl(G_{r_E(n,k)}\bigr).$$
--
--   **Role.** This is the non-bipartite part of the upper bound $M_{C_k}(n)\le\lceil\log_{k-1}(2n+k^2-5k)\rceil$ for even $k$ in Theorem 1.2 of Fabian, Morris and Szabó: once all pairs are adjacent, the process has stopped. It plays the role of Theorem 4.2(iii) of the paper in the Lean proof, and is assembled from the fold-walk lemmas (short, mid-length and long walks).
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_ab.hex_1f.Def_FMS1_Even_RE
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

namespace Cycbp

theorem adj_rE_nonbip (k : ℕ) (hk : 4 ≤ k) (heven : Even k) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      Fintype.card V ≤ n → G.Connected → k + 1 ≤ Fintype.card V → 0 < runTime k G →
      ¬ G.Colorable 2 → ∀ x y : V, x ≠ y → (proc k G (rE n k)).Adj x y := by sorry

end Cycbp
