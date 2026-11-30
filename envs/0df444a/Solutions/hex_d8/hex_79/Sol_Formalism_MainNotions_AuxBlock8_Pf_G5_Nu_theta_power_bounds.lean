-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.G5.Nu.theta_power_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:33:14.943037+00:00
-- url     : https://prove2.me/submissions/b80545a6-c7c7-4555-9421-2281c532a12d

import Definitions.hex_2b.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SecondConstantNonneg
import Definitions.hex_47.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NumData
import Definitions.hex_13.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_ThirdEstimateOfNumericFacts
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
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.G5
variable {D : D7} {L : SizeData₂ D}
open Formalism.MainNotions.AuxBlock8.Pf.G5.Nu
namespace Formalism.MainNotions.AuxBlock8.Pf.G5.Nu
theorem _root_.solution (x k θ Xpp : ℝ) (hx : 16 ≤ x) (hk4 : x ^ 4 ≤ k) (hθ : θ = 1 / (k * x ^ 13)) (hX : 16 ≤ Xpp) :
    0 ≤ θ ∧ 8 * x * θ ^ 2 ≤ (x ^ 16)⁻¹ ∧ 16 * x * θ ≤ (x ^ 16)⁻¹ * Xpp := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hk0 : 0 < k := lt_of_lt_of_le (by positivity) hk4
  have hkx : x ^ 17 ≤ k * x ^ 13 := by
    calc x ^ 17 = x ^ 4 * x ^ 13 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hk4 (pow_pos hx0 13).le
  have hθle : θ ≤ (x ^ 17)⁻¹ := by
    rw [hθ, one_div]
    exact inv_anti₀ (by positivity) hkx
  have hθ0 : 0 ≤ θ := by rw [hθ]; positivity
  have hx16p : 0 < x ^ 16 := by positivity
  have hx17p : 0 < x ^ 17 := by positivity
  refine ⟨hθ0, ?_, ?_⟩
  · have h1 : θ ^ 2 ≤ ((x ^ 17)⁻¹) ^ 2 := pow_le_pow_left₀ hθ0 hθle 2
    have h2 : 8 * x * ((x ^ 17)⁻¹) ^ 2 ≤ (x ^ 16)⁻¹ := by
      have e1 : 8 * x * ((x ^ 17)⁻¹) ^ 2 = (8 * (x ^ 17)⁻¹) * (x ^ 16)⁻¹ := by field_simp
      rw [e1]
      have h3 : (8 : ℝ) ≤ x ^ 17 := le_trans (by linarith) (le_self_pow₀ hx1 (by norm_num))
      have h4 : 8 * (x ^ 17)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one hx17p]; exact h3
      calc (8 * (x ^ 17)⁻¹) * (x ^ 16)⁻¹ ≤ 1 * (x ^ 16)⁻¹ := mul_le_mul_of_nonneg_right h4 (by positivity)
        _ = _ := one_mul _
    exact le_trans (mul_le_mul_of_nonneg_left h1 (by positivity)) h2
  · have h1 : 16 * x * θ ≤ 16 * x * (x ^ 17)⁻¹ := mul_le_mul_of_nonneg_left hθle (by positivity)
    have h2 : 16 * x * (x ^ 17)⁻¹ = (x ^ 16)⁻¹ * 16 := by field_simp
    calc 16 * x * θ ≤ (x ^ 16)⁻¹ * 16 := by rw [← h2]; exact h1
      _ ≤ _ := mul_le_mul_of_nonneg_left hX (by positivity)
end Formalism.MainNotions.AuxBlock8.Pf.G5.Nu
