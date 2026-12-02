-- Prove2me | solution 2 for GlobalTheory.ConcaveTwist.twV_le_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:04:34.337619+00:00
-- url     : https://prove2.me/submissions/59956777-5ee4-44a7-9339-f54646df58e7

import Mathlib
import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
import Definitions.hex_74.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConcaveTwistEtaInequalities
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Metric ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y GlobalTheory.OTY GlobalTheory.Published.L2Extension
open scoped ENNReal ContDiff
open GlobalTheory GlobalTheory.ConcaveTwist
namespace GlobalTheory.ConcaveTwist
theorem _root_.solution (T y : ℝ) (hy : 0 ≤ y) : twV T y ≤ y := by
  have : twShift T ≤ Real.log (1 + Real.exp (y - T)) := by
    unfold twShift
    apply Real.log_le_log (by positivity)
    have := Real.exp_le_exp.mpr (show -T ≤ y - T by linarith)
    linarith
  unfold twV; linarith
end GlobalTheory.ConcaveTwist
