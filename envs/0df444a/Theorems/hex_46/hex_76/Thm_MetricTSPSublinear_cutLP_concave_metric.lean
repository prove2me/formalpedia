-- Prove2me | Theorems.hex_46.hex_76.Thm_MetricTSPSublinear_cutLP_concave_metric
-- name    : MetricTSPSublinear.cutLP_concave_metric
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:01:44.31655+00:00
-- url     : https://prove2.me/theorems/46765860-7575-58d6-a0ab-25b647bac581
-- title:
--   Concavity in the metric: $aK_{d_1}+bK_{d_2}\le K_{ad_1+bd_2}$
-- statement:
--   Concavity of the Cut LP value of Azarmehr–Behnezhad as a function of the metric. $K(S)$ is the optimal value of the Cut LP (P) of Section 2.1.1 on the metric induced by $S$ (Section 4.2).
--
--   **Setting.** $d_1,d_2$ are metrics on $V=\{0,\dots,n-1\}$, $a,b\ge0$, and $S\subseteq V$. Write $K_d(S)$ for the Cut LP value of the metric $d$ induced on $S$, and consider the combination $(a d_1+b d_2)(u,v)=a\,d_1(u,v)+b\,d_2(u,v)$.
--
--   **Claim.**
--   $$a\,K_{d_1}(S)+b\,K_{d_2}(S)\;\le\;K_{a d_1+b d_2}(S).$$
--
--   With $a+b=1$ this says that $d\mapsto K_d(S)$ is concave on the cone of metrics. With $a=b=1$ it says $K$ is superadditive: the Cut LP value of a sum of metrics is at least the sum of the values. For example, if the metric splits as a sum of simpler metrics (a cut decomposition), each part contributes a lower bound.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 2.1.1 Cut LP (P) (p.2); Section 4.2 induced value K(S) (p.14)

import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP

namespace MetricTSPSublinear

theorem cutLP_concave_metric {n : ℕ} (d₁ d₂ : Fin n → Fin n → ℝ) (hd₁ : DoublingMST.IsMetric d₁)
    (hd₂ : DoublingMST.IsMetric d₂) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (S : Finset (Fin n)) :
    a * cutLP d₁ S + b * cutLP d₂ S ≤ cutLP (fun u v => a * d₁ u v + b * d₂ u v) S := by sorry

end MetricTSPSublinear
