-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_log_le_of_abs_sub_le_aa239cf9c0d3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:05:58.908766+00:00
-- url     : https://prove2.me/submissions/2333bae5-f8a9-4c49-8fce-17c37b049d3c

import Mathlib
import Definitions.hex_e6.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StTailShift
import Definitions.hex_8a.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_IntegrableOnTargetOfMIntegrable
import Definitions.hex_0c.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PTailShift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot mInt MIntegrable locDens)
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
theorem _root_.solution {B a b : ℝ} (hb : Real.exp 1 ≤ b) (ha : 0 < a) (hab : |a - b| ≤ B) :
    Real.log a ≤ (1 + max B 0) * Real.log b := by
  have hb0 : 0 < b := lt_of_lt_of_le (Real.exp_pos 1) hb
  have hlb : 1 ≤ Real.log b := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hb
  have hB : 0 ≤ max B 0 := le_max_right _ _
  have hb1 : 1 ≤ b := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hb
  have h1 : a ≤ b * (1 + max B 0) := by
    have := (abs_le.1 hab).2
    have := le_max_left B 0
    nlinarith [mul_nonneg (sub_nonneg.2 hb1) hB]
  calc Real.log a ≤ Real.log (b * (1 + max B 0)) := Real.log_le_log ha h1
    _ = Real.log b + Real.log (1 + max B 0) := Real.log_mul hb0.ne' (by positivity)
    _ ≤ Real.log b + max B 0 := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + max B 0 by positivity)]
    _ ≤ (1 + max B 0) * Real.log b := by nlinarith [mul_nonneg hB (sub_nonneg.2 hlb)]
end GroundTheory.Heights₂.Heights.AnalyticLimit
