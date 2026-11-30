-- Prove2me | Theorems.hex_1c.hex_30.Thm_MetricTSPSublinear_tsp_three_points
-- name    : MetricTSPSublinear.tsp_three_points
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:37:16.734283+00:00
-- url     : https://prove2.me/theorems/1c30c925-9d90-4a09-a5e8-f0b00b860d38
-- title:
--   Three points: $\mathrm{TSP}$ = perimeter $=2K$
-- statement:
--   On three points the Held–Karp relaxation is exact and the optimal tour is the perimeter. This is the base case of the comparison between $\mathrm{TSP}$ and the Cut LP value $K$ in **Claim 3.3** of Azarmehr–Behnezhad ("$\max(M,2K)\le\mathrm{TSP}\le M+K$"); here the lower bound $2K\le\mathrm{TSP}$ is attained.
--
--   **Setting.** Let $d$ be a metric on three points $\{0,1,2\}$, with optimal tour length $\mathrm{TSP}$ and Cut LP value $K$.
--
--   **Claim.**
--   $$\mathrm{TSP}=d(0,1)+d(1,2)+d(2,0)=2K .$$
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Claim 3.3 (Section 3, p.11)

import Definitions.hex_fa.hex_29.Def_MetricTSP_model
import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP

namespace MetricTSPSublinear

theorem tsp_three_points (d : Fin 3 → Fin 3 → ℝ) (hd : DoublingMST.IsMetric d) :
    MetricTSP.tspOpt d = d 0 1 + d 1 2 + d 2 0 ∧
      MetricTSP.tspOpt d = 2 * cutLP d Finset.univ := by
  sorry

end MetricTSPSublinear
