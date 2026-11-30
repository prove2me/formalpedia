-- Prove2me | Theorems.hex_05.hex_27.Thm_MetricTSPSublinear_tour_ge_mst_add_edge
-- name    : MetricTSPSublinear.tour_ge_mst_add_edge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:13:10.805311+00:00
-- url     : https://prove2.me/theorems/052716cd-fb86-5519-8308-cd5e9d0ffc11
-- title:
--   Tour $\ge M+$ any of its edges
-- statement:
--   Every tour costs at least the MST weight plus the length of any one of its edges. Applied to an optimal tour and its longest edge, this gives $\mathrm{TSP}\ge M+\ell_{\max}$, where $\ell_{\max}$ is the longest edge of the optimal tour. This sharpens the lower bound $M\le\mathrm{TSP}$ of **Claim 3.3** of Azarmehr–Behnezhad and generalizes `tsp_ge_mst_add_min`, where the deleted edge is only known to be at least the minimum distance.
--
--   **Setting.** Let $d$ be a metric on $V=\{0,\dots,n-1\}$ with $n\ge1$, and let $M$ be its minimum spanning tree weight. Let $\pi$ be a tour (a cyclic ordering of $V$) with cost $\mathrm{cost}(\pi)=\sum_i d(\pi(i),\pi(i+1))$, indices modulo $n$.
--
--   **Claim.** For every position $i$,
--   $$M+d\bigl(\pi(i),\pi(i+1)\bigr)\;\le\;\mathrm{cost}(\pi).$$
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Claim 3.3 (Section 3, p.11; lower bound M <= TSP)

import Definitions.hex_fa.hex_29.Def_MetricTSP_model
import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight

namespace MetricTSPSublinear

theorem tour_ge_mst_add_edge {n : ℕ} (hn : 1 ≤ n) (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (π : Equiv.Perm (Fin n)) (i : Fin n) :
    DoublingMST.mstWeight d + d (π i) (π (finRotate n i)) ≤ MetricTSP.tourCost d π := by
  sorry

end MetricTSPSublinear
