-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_abs_log_mul_exp_le_084544b600c8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:18:55.40378+00:00
-- url     : https://prove2.me/submissions/d0e3c522-d921-47f5-93e7-3fdda8cc2cba

import Mathlib
import Definitions.hex_87.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLogNormSecIntegrable
import Definitions.hex_07.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeN
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_12.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PLogNormSecIntegrable
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_3b.hex_86.Thm_ReciprocityTheory_AnForm_M_locDensCont
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsSection MIntegrable logNormSec locDens
  locDensCont)
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
theorem _root_.solution {a : ℝ} (t : ℝ) (ha : 0 ≤ a) :
    |Real.log (a * Real.exp t)| ≤ |Real.log a| + |t| := by
  rcases ha.eq_or_lt with h | h
  · subst h; simp
  · rw [Real.log_mul h.ne' (Real.exp_pos t).ne', Real.log_exp]; exact abs_add_le _ _
end GroundTheory.Heights₂.Heights.AnalyticLimit
