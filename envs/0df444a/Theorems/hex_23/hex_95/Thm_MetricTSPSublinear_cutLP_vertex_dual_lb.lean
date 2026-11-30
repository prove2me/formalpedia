-- Prove2me | Theorems.hex_23.hex_95.Thm_MetricTSPSublinear_cutLP_vertex_dual_lb
-- name    : MetricTSPSublinear.cutLP_vertex_dual_lb
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:15:03.818585+00:00
-- url     : https://prove2.me/theorems/2395faf8-994d-5004-8cbc-c45a90763274
-- title:
--   Singleton-cut dual: $y_u+y_v\le d(u,v)\Rightarrow\sum_{v\in S}y_v\le K(S)$
-- statement:
--   The vertex-packing (singleton-cut) lower bound for the induced Cut LP value $K(S)$ of Azarmehr–Behnezhad (Section 2.1.1, LP (P); Section 4.2: "$K(S)$ is the optimal value of the Cut LP on the metric induced by a vertex set $S$"). It is the restriction of LP duality for (P) to dual solutions supported on singleton cuts.
--
--   **Setting.** $d$ is a metric on $V=\{0,\dots,n-1\}$ and $S\subseteq V$ with $|S|\ge2$. Let $y:V\to\mathbb R$ be nonnegative on $S$ and satisfy the packing constraints
--   $$y_u+y_v\;\le\;d(u,v)\qquad\text{for all distinct }u,v\in S.$$
--
--   **Claim.**
--   $$\sum_{v\in S}y_v\;\le\;K(S).$$
--
--   Special cases include the nearest-neighbour bound ($y_v=\tfrac12 d(v,S\setminus\{v\})$), the net-size bound for $r$-separated sets ($y_v=r/2$), and the exact value on three points ($y_a=\tfrac12(d_{ab}+d_{ac}-d_{bc})$, and so on). It is also exact for the leaves of a star metric ($y_i$ equal to the leaf distances).
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 2.1.1 Cut LP (P) and its dual (p.2); Section 4.2 induced value K(S) (p.14)

import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP

namespace MetricTSPSublinear

theorem cutLP_vertex_dual_lb {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (S : Finset (Fin n)) (hS : 2 ≤ S.card) (y : Fin n → ℝ) (hy0 : ∀ v ∈ S, 0 ≤ y v)
    (hyd : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → y u + y v ≤ d u v) :
    ∑ v ∈ S, y v ≤ cutLP d S := by sorry

end MetricTSPSublinear
