-- Prove2me | Theorems.hex_46.hex_d9.Thm_MetricTSPSublinear_cutLP_metric_compare
-- name    : MetricTSPSublinear.cutLP_metric_compare
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:00:41.582905+00:00
-- url     : https://prove2.me/theorems/46d9972b-baac-5ec1-8fc8-884b21d7b797
-- title:
--   Cut LP under metric distortion: $d\le d'\le c\,d\Rightarrow K_d\le K_{d'}\le c\,K_d$
-- statement:
--   Stability of the induced Cut LP value $K(S)$ of Azarmehr–Behnezhad (Section 2.1.1, LP (P); Section 4.2, $K(S)$) under multiplicative distortion of the metric. The paper's estimators and $(1+\varepsilon)$-approximate quantities rely on this: a distance oracle or metric that approximates $d$ up to a factor $c$ changes $K$ by at most the same factor.
--
--   **Setting.** $d$ and $d'$ are metrics on $V=\{0,\dots,n-1\}$, and $c\ge0$. Write $K_d(S)$ for the Cut LP value of $d$ induced on $S\subseteq V$, and $K_{d'}(S)$ likewise.
--
--   **Claim.** Suppose that for all $u,v\in V$
--   $$d(u,v)\;\le\;d'(u,v)\;\le\;c\,d(u,v).$$
--   Then for every $S\subseteq V$,
--   $$K_d(S)\;\le\;K_{d'}(S)\;\le\;c\,K_d(S).$$
--
--   In particular, with $c=1+\varepsilon$, a $(1+\varepsilon)$-approximation of all distances gives a $(1+\varepsilon)$-approximation of every induced Cut LP value. The two inequalities say that $K$ is monotone in the metric and positively homogeneous of degree one.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 2.1.1 Cut LP (P) (p.2); Section 4.2 induced value K(S) (p.14)

import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP

namespace MetricTSPSublinear

theorem cutLP_metric_compare {n : ℕ} (d d' : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (hd' : DoublingMST.IsMetric d') (c : ℝ) (hc : 0 ≤ c)
    (hle : ∀ u v, d u v ≤ d' u v) (hge : ∀ u v, d' u v ≤ c * d u v) (S : Finset (Fin n)) :
    cutLP d S ≤ cutLP d' S ∧ cutLP d' S ≤ c * cutLP d S := by sorry

end MetricTSPSublinear
