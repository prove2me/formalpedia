-- Prove2me | solution 1 for GlobalTheory.L2Kaehler.isComplete_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:33:15.461038+00:00
-- url     : https://prove2.me/submissions/871e624c-4f7c-4531-8056-e00899637125

import Mathlib
import Definitions.hex_e9.hex_5b.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_EuclideanAtlasPointwiseNormSqUnitSection
import Definitions.hex_41.hex_ea.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_AApproxF
import Definitions.hex_da.hex_a8.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_CommFderivApply
import Definitions.hex_61.hex_ca.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsCompleteOfCompactBalls_ec0e3d2d5aa980ac
import Theorems.hex_f5.hex_23.Thm_GlobalTheory_L2Kaehler_isComplete_of_compact_balls
import Theorems.hex_a1.hex_7e.Thm_GlobalTheory_L2Kaehler_lengthDist_flat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.L2Kaehler
open MeasureTheory Filter Topology ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y
open scoped ContDiff ENNReal Matrix ComplexOrder
noncomputable section
variable {n : ℕ}
open ReciprocityTheory.L2DbarEstimates.Y.ExponentialProfileBounds
namespace GlobalTheory.L2Kaehler
theorem _root_.solution : IsComplete (atlas n) (fun _ _ => 1) := by
  refine isComplete_of_compact_balls _ _ zero_lt_one fun x =>
    ⟨Metric.closedBall x 1, isCompact_closedBall x 1, fun y hy => ?_⟩
  rw [lengthDist_flat, edist_dist, ENNReal.ofReal_lt_one] at hy
  exact Metric.mem_closedBall'.2 hy.le
end GlobalTheory.L2Kaehler
