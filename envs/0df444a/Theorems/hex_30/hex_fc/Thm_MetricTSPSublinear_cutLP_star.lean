-- Prove2me | Theorems.hex_30.hex_fc.Thm_MetricTSPSublinear_cutLP_star
-- name    : MetricTSPSublinear.cutLP_star
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:29:53.164715+00:00
-- url     : https://prove2.me/theorems/30fc9f82-6c16-5c81-87b9-f9be8a54ba9b
-- title:
--   Cut LP on star metrics: $d(u,v)=r_u+r_v\Rightarrow K(S)=\sum_v r_v$
-- statement:
--   The exact value of the Cut LP (P) of Azarmehr–Behnezhad (Section 2.1.1) on star-type metrics. It is the standard example behind the overview's dichotomy "$\mathrm{TSP}\approx M\Rightarrow K\approx M/2$" (Section 2.1). Values $K(S)$ are induced Cut LP values as in Section 4.2.
--
--   **Setting.** $d$ is a metric on $V=\{0,\dots,n-1\}$ and $S\subseteq V$ with $|S|\ge2$. Suppose there are radii $r_v\ge0$ ($v\in S$) such that
--   $$d(u,v)=r_u+r_v\qquad\text{for all distinct }u,v\in S,$$
--   as for the leaves of a weighted star.
--
--   **Claim.**
--   $$K(S)=\sum_{v\in S}r_v.$$
--
--   For instance, the uniform metric $d\equiv1$ on $k\ge2$ points ($r_v=\tfrac12$) has $K=k/2$. Its MST weight is $M=k-1$ and its optimal tour has length $k$. So $K\approx M/2$ while $\mathrm{TSP}\approx M$, which is the regime singled out in the overview.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 2.1 overview (TSP ≈ M implies K ≈ M/2), Section 2.1.1 Cut LP (P) (p.2); Section 4.2 induced value K(S) (p.14)

import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP

namespace MetricTSPSublinear

theorem cutLP_star {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (S : Finset (Fin n)) (hS : 2 ≤ S.card) (r : Fin n → ℝ) (hr : ∀ v ∈ S, 0 ≤ r v)
    (hstar : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → d u v = r u + r v) :
    cutLP d S = ∑ v ∈ S, r v := by sorry

end MetricTSPSublinear
