-- Prove2me | Theorems.hex_3c.hex_ed.Thm_MetricTSPSublinear_star_metric_tsp
-- name    : MetricTSPSublinear.star_metric_tsp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:59:27.066307+00:00
-- url     : https://prove2.me/theorems/3ceddf49-fcb5-5ebd-b90c-e9fc9bbaec01
-- title:
--   Star metrics: $\mathrm{TSP}=2\sum_v r_v=2K$
-- statement:
--   On star-type metrics the Held–Karp bound is exact: the optimal tour has length exactly $2K$. This complements the lower bound $2K\le\mathrm{TSP}$ of **Claim 3.3** of Azarmehr–Behnezhad ("$\max(M,2K)\le\mathrm{TSP}\le M+K$") and the overview's discussion of the regime $\mathrm{TSP}\approx M$ (Section 2.1).
--
--   **Setting.** $d$ is a metric on $V=\{0,\dots,n-1\}$, $n\ge2$, with radii $r_v\ge0$ such that
--   $$d(u,v)=r_u+r_v\qquad(u\ne v),$$
--   as for the leaves of a weighted star. Let $\mathrm{TSP}$ be the optimal tour length and $K$ the Cut LP value on $V$.
--
--   **Claim.**
--   $$\mathrm{TSP}=2\sum_{v}r_v=2K .$$
--
--   For example, the uniform metric ($r\equiv\frac12$) gives $\mathrm{TSP}=n$. For these metrics every tour is optimal, and the Held–Karp relaxation has no integrality gap.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Claim 3.3 (Section 3, p.11); overview Section 2.1

import Definitions.hex_fa.hex_29.Def_MetricTSP_model
import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP

namespace MetricTSPSublinear

theorem star_metric_tsp {n : ℕ} (hn : 2 ≤ n) (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (r : Fin n → ℝ) (hr : ∀ v, 0 ≤ r v) (hstar : ∀ u v, u ≠ v → d u v = r u + r v) :
    MetricTSP.tspOpt d = 2 * ∑ v, r v ∧ MetricTSP.tspOpt d = 2 * cutLP d Finset.univ := by
  sorry

end MetricTSPSublinear
