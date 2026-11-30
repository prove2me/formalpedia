-- Prove2me | Theorems.hex_00.hex_ec.Thm_MetricTSPSublinear_mst_union_le_general
-- name    : MetricTSPSublinear.mst_union_le_general
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:04:32.225664+00:00
-- url     : https://prove2.me/theorems/00ecdfd9-470c-5f28-bf13-838e772caf5a
-- title:
--   Spanning-tree gluing for arbitrary covers
-- statement:
--   Spanning-tree gluing for arbitrary covers. If two point sets $S$ and $T$ (possibly overlapping, possibly listed with repetitions) together cover the space, then $M(S\cup T)\le M(S)+M(T)+d(s,t)$ for any $s\in S$, $t\in T$. This removes the disjointness and injectivity assumptions of `mst_union_le`. It is the form needed when pieces of a decomposition share points, as in the overlapping clusters and representatives of Azarmehr–Behnezhad (Sections 5 and 8; cf. Claim 3.2).
--
--   **Setting.** Let $d$ be a metric on $V=\{0,\dots,n-1\}$, and let $\iota_1:\{0,\dots,m_1-1\}\to V$ and $\iota_2:\{0,\dots,m_2-1\}\to V$ be arbitrary maps whose images cover $V$. Write $d_{\iota_k}(i,j)=d(\iota_k(i),\iota_k(j))$ for the induced instances and $M(\cdot)$ for MST weight.
--
--   **Claim.** For all $a<m_1$ and $b<m_2$,
--   $$M(d)\;\le\;M(d_{\iota_1})+M(d_{\iota_2})+d\bigl(\iota_1(a),\iota_2(b)\bigr).$$
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Claim 3.2 and component-wise MST accounting (Sections 5, 8)

import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight

namespace MetricTSPSublinear

theorem mst_union_le_general {n m₁ m₂ : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (ι₁ : Fin m₁ → Fin n) (ι₂ : Fin m₂ → Fin n)
    (hcov : ∀ u, (∃ j, ι₁ j = u) ∨ (∃ j, ι₂ j = u)) (a : Fin m₁) (b : Fin m₂) :
    DoublingMST.mstWeight d ≤ DoublingMST.mstWeight (fun i j => d (ι₁ i) (ι₁ j)) +
      DoublingMST.mstWeight (fun i j => d (ι₂ i) (ι₂ j)) + d (ι₁ a) (ι₂ b) := by
  sorry

end MetricTSPSublinear
