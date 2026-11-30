-- Prove2me | Theorems.hex_32.hex_4b.Thm_MetricTSPSublinear_tau_double_cover
-- name    : MetricTSPSublinear.tau_double_cover
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:05:42.271712+00:00
-- url     : https://prove2.me/theorems/324b3745-5f9d-558c-a44d-ce8e534753df
-- title:
--   Sec 9.2.2: $\tau=\sum_P\tau_P$ equals half the max matching of the union's double cover
-- statement:
--   The reduction of $\tau$ to a single matching problem in **Section 9.2.2 (Estimating $\tau$)** of Azarmehr–Behnezhad: "Recall that a conflict graph is defined for each cell to join these shortenings, with $\tau_P$ denoting the weight of a minimum fractional vertex cover. To estimate $\tau=\sum_P\tau_P$, we consider the union of these conflict graphs, and estimate the maximum matching on the double cover."
--
--   **Setting.**
--
--   1. $G$ is a finite simple graph on $V$ (the union of the per-cell conflict graphs).
--   2. $c:V\to I$ assigns each vertex (segment) to a cell, and every edge of $G$ joins two vertices of the same cell.
--   3. $G_P$ is the subgraph of $G$ induced on the vertices of cell $P$.
--   4. $\tau(H)$ is the value of a minimum fractional vertex cover of $H$, i.e. the infimum of $\sum_v y_v$ over $0\le y\le1$ with $y_u+y_v\ge1$ on every edge.
--   5. $\mu(H)$ is the maximum matching size, and $G^{(2)}$ is the bipartite double cover of $G$, with vertices $(b,v)$ for $b\in\{0,1\}$ and edges $(0,u)(1,v)$ and $(1,u)(0,v)$ for each edge $uv$ of $G$.
--
--   **Claim.**
--   $$\tau(G)=\sum_{P}\tau(G_P)\qquad\text{and}\qquad2\sum_P\tau(G_P)=\mu\bigl(G^{(2)}\bigr).$$
--
--   So the total weight $\tau=\sum_P\tau_P$ lost in combining the contracted cells is half the maximum matching of the double cover of the union graph. This is the quantity the RGMM-based estimator approximates.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 9.2.2 (Estimating tau), 'To estimate tau = sum_P tau_P, we consider the union of these conflict graphs, and estimate the maximum matching on the double cover' (p.38)

import Definitions.hex_de.hex_56.Def_GraphMatching_basic

namespace MetricTSPSublinear

theorem tau_double_cover {ι V : Type} [Fintype ι] [DecidableEq ι] [Fintype V]
    (G : SimpleGraph V) (c : V → ι) (hc : ∀ u v, G.Adj u v → c u = c v) :
    GraphMatching.fracVC G = ∑ P, GraphMatching.fracVC (G.comap (fun w : {v // c v = P} => w.1)) ∧
    2 * ∑ P, GraphMatching.fracVC (G.comap (fun w : {v // c v = P} => w.1)) =
      (GraphMatching.matchingNumber (GraphMatching.doubleCover G) : ℝ) := by sorry

end MetricTSPSublinear
