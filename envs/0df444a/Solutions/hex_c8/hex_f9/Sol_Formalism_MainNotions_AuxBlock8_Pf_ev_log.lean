-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.ev_log
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T07:26:10.936981+00:00
-- url     : https://prove2.me/submissions/ebc72112-19be-4338-b347-228fcd491521

import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SlopeEstimateOfLemmaBSlopeLine
import Definitions.hex_fe.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_MeanNum
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
namespace Formalism.MainNotions.AuxBlock8.Pf
theorem _root_.solution (c α : ℝ) (hα : 0 < α) : ∀ᶠ x : ℝ in atTop, c * Real.log x ≤ x ^ α := by
  have h := (isLittleO_log_rpow_atTop hα).def (c := 1 / (|c| + 1)) (by positivity)
  filter_upwards [h, eventually_ge_atTop 1] with x hx h1
  have hl : 0 ≤ Real.log x := Real.log_nonneg h1
  have hp : 0 ≤ x ^ α := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_of_nonneg hl, Real.norm_of_nonneg hp] at hx
  have h2 : (0 : ℝ) < |c| + 1 := by positivity
  have h3 : (|c| + 1) * Real.log x ≤ x ^ α := by
    calc (|c| + 1) * Real.log x ≤ (|c| + 1) * (1 / (|c| + 1) * x ^ α) := mul_le_mul_of_nonneg_left hx h2.le
      _ = x ^ α := by field_simp
  have h4 : c ≤ |c| + 1 := by linarith [le_abs_self c]
  nlinarith
end Formalism.MainNotions.AuxBlock8.Pf
