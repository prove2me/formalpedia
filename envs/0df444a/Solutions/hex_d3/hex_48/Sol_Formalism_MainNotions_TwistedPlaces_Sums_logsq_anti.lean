-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.Sums.logsq_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:25:38.90107+00:00
-- url     : https://prove2.me/submissions/a99bfce8-a162-4404-933e-65e9e506aa56

import Mathlib
import Definitions.hex_bb.hex_a0.Def_Development_AutomorphicArithmetic_ResidueCharacters_SumLogDivSqModPmOneLe
import Theorems.hex_1b.hex_82.Thm_Formalism_MainNotions_TwistedPlaces_Sums_log_sub_le
import Theorems.hex_6e.hex_c1.Thm_Formalism_MainNotions_TwistedPlaces_Sums_log_ge_one_of_three

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedPlaces Formalism.MainNotions.TwistedPlaces.Sums
open Real Finset
namespace Formalism.MainNotions.TwistedPlaces.Sums
theorem _root_.solution {u Y : ℝ} (hY : 3 ≤ Y) (hu : Y ≤ u) :
    Real.log u / u ^ 2 ≤ Real.log Y / Y ^ 2 := by
  have hY0 : 0 < Y := by linarith
  have hu0 : 0 < u := by linarith
  have hl := log_ge_one_of_three hY
  have hb := log_sub_le hY0 hu0
  have hd : (Real.log u - Real.log Y) * Y ≤ u - Y := by
    have := mul_le_mul_of_nonneg_right hb hY0.le
    have e : (u - Y) / Y * Y = u - Y := by field_simp
    linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl), mul_nonneg (sub_nonneg.mpr hu) hY0.le,
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)) (by linarith : (0:ℝ) ≤ u + Y),
    mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hu)]
end Formalism.MainNotions.TwistedPlaces.Sums
