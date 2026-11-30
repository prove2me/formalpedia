-- Prove2me | Theorems.hex_36.hex_37.Thm_MetricTSPSublinear_half_integral_cover
-- name    : MetricTSPSublinear.half_integral_cover
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:48:45.737696+00:00
-- url     : https://prove2.me/theorems/363776b8-9f93-587b-9364-cbd8558d19e8
-- title:
--   Optimal fractional vertex covers can be chosen half-integral
-- statement:
--   Half-integrality of optimal fractional vertex covers, used in the proof of **Claim 7.1** of Azarmehr–Behnezhad. The proof says "along a path starting at a fragment root, the cover values occur in the order $1,\frac12,0$", which presupposes an optimal cover of the conflict graph with values in $\{0,\frac12,1\}$. Section 9.2.2 obtains the cover value from the bipartite double cover: "Recall that $G$ is the bipartite double cover, and hence $\tau=\frac\sigma2\mu(G)$."
--
--   **Setting.** $G$ is a finite simple graph. A fractional vertex cover is a map $y:V\to[0,1]$ with $y_u+y_v\ge1$ for every edge $uv$. The fractional vertex cover number is
--   $$\tau^*(G)=\inf\Big\{\sum_vy_v:\ y\text{ a fractional vertex cover}\Big\}.$$
--
--   **Claim.** There is an optimal fractional vertex cover that is half-integral: a fractional vertex cover $y$ with
--   $$y_v\in\{0,\tfrac12,1\}\ \text{for all }v,\qquad\sum_vy_v=\tau^*(G).$$
--
--   This is the classical half-integrality theorem of Nemhauser and Trotter. It is what allows the paper to assume $y_e\in\{0,\frac12,1\}$ in Claim 7.1, which is the hypothesis `hy` of the published `claim_7_1_domination`.
--
--   **Formalization Note** The fractional vertex cover and $\tau^*$ are `GraphMatching.IsFracVC` and `GraphMatching.fracVC` from the published definition `GraphMatching_basic`.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, proof of Claim 7.1 (p.24) and Section 9.2.2 (p.41); Nemhauser, Trotter, Vertex packings: structural properties and algorithms, Math. Programming 8 (1975), Theorem 1

import Mathlib
import Definitions.hex_de.hex_56.Def_GraphMatching_basic

namespace MetricTSPSublinear

theorem half_integral_cover {V : Type} [Fintype V] (G : SimpleGraph V) :
    ∃ y : V → ℝ, GraphMatching.IsFracVC G y ∧ (∀ v, y v = 0 ∨ y v = 1 / 2 ∨ y v = 1) ∧
      ∑ v, y v = GraphMatching.fracVC G := by sorry

end MetricTSPSublinear
