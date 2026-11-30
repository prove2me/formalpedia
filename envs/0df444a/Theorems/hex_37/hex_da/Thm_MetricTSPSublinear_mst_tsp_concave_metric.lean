-- Prove2me | Theorems.hex_37.hex_da.Thm_MetricTSPSublinear_mst_tsp_concave_metric
-- name    : MetricTSPSublinear.mst_tsp_concave_metric
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:51:02.682131+00:00
-- url     : https://prove2.me/theorems/37da9f26-e77c-5f4c-a211-cc65b786b27f
-- title:
--   $M$ and $\mathrm{TSP}$ are concave in the metric
-- statement:
--   $M$ and $\mathrm{TSP}$ are concave (indeed superlinear) functions of the metric on the cone of metrics. For metrics $d_1,d_2$ and $a,b\ge0$,
--   $$a\,\Phi(d_1)+b\,\Phi(d_2)\le\Phi(a\,d_1+b\,d_2)\qquad\text{for }\Phi\in\{M,\mathrm{TSP}\}.$$
--   This is the $M$/$\mathrm{TSP}$ counterpart of `cutLP_concave_metric`. Together they say that all three quantities compared in Claims 3.2–3.3 of Azarmehr–Behnezhad behave as concave functionals under mixing of metrics. This lets lower bounds for the pieces of a decomposed metric (cf. `claim_3_2_layer_cake`) transfer to the whole.
--
--   **Setting.** Let $d_1,d_2$ be metrics on $V=\{0,\dots,n-1\}$ and $a,b\ge0$ reals.
--
--   **Claim.**
--
--   1. $a\,M(d_1)+b\,M(d_2)\le M(a\,d_1+b\,d_2)$.
--   2. $a\,\mathrm{TSP}(d_1)+b\,\mathrm{TSP}(d_2)\le\mathrm{TSP}(a\,d_1+b\,d_2)$.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Claims 3.2-3.3 (Section 3; layer-cake decomposition of the metric)

import Definitions.hex_fa.hex_29.Def_MetricTSP_model
import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight

namespace MetricTSPSublinear

theorem mst_tsp_concave_metric {n : ℕ} (d₁ d₂ : Fin n → Fin n → ℝ) (hd₁ : DoublingMST.IsMetric d₁)
    (hd₂ : DoublingMST.IsMetric d₂) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * DoublingMST.mstWeight d₁ + b * DoublingMST.mstWeight d₂ ≤
      DoublingMST.mstWeight (fun u v => a * d₁ u v + b * d₂ u v) ∧
    a * MetricTSP.tspOpt d₁ + b * MetricTSP.tspOpt d₂ ≤
      MetricTSP.tspOpt (fun u v => a * d₁ u v + b * d₂ u v) := by
  sorry

end MetricTSPSublinear
