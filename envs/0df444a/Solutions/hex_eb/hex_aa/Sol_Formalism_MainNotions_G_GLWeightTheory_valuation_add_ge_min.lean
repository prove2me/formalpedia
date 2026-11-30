-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.valuation_add_ge_min
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:58:28.627314+00:00
-- url     : https://prove2.me/submissions/3856a3e0-7280-47e9-b81d-1f1043dfa8ed

import Definitions.hex_b6.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_FockLatticeFiniteSpanning
import Definitions.hex_a4.hex_57.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ValuationNonnegIffIntegral
import Theorems.hex_cb.hex_4d.Thm_Formalism_MainNotions_G_GLWeightTheory_dvr_order_add_ge_min
import Theorems.hex_e6.hex_9d.Thm_Formalism_MainNotions_G_GLWeightTheory_valuation_zero_alt
import Theorems.hex_f1.hex_4a.Thm_Formalism_MainNotions_G_GLWeightTheory_valuation_eq_of_fraction
import Theorems.hex_e6.hex_9c.Thm_Formalism_MainNotions_G_GLWeightTheory_exists_fraction_of_ne_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (p : ℕ) (x y : KK O) : min (vK p x) (vK p y) ≤ vK p (x + y) := by
  by_cases hx : x = 0
  · rw [hx, zero_add, valuation_zero_alt]
    exact min_le_right _ _
  by_cases hy : y = 0
  · rw [hy, add_zero, valuation_zero_alt]
    exact min_le_left _ _
  by_cases hxy : x + y = 0
  · rw [hxy, valuation_zero_alt]
    exact le_top
  obtain ⟨a, b, ha, hb, hab⟩ := exists_fraction_of_ne_zero x hx
  obtain ⟨c, d, hc, hd, hcd⟩ := exists_fraction_of_ne_zero y hy
  have hinj := IsFractionRing.injective O (KK O)
  have hbd : b * d ≠ 0 := mul_ne_zero hb hd
  have hbd' : algebraMap O (KK O) (b * d) ≠ 0 := (map_ne_zero_iff _ hinj).2 hbd
  have e1 : x * algebraMap O (KK O) (b * d) = algebraMap O (KK O) (a * d) := by
    rw [map_mul, map_mul, ← hab]; ring
  have e2 : y * algebraMap O (KK O) (b * d) = algebraMap O (KK O) (c * b) := by
    rw [map_mul, map_mul, ← hcd]; ring
  have e3 : (x + y) * algebraMap O (KK O) (b * d) = algebraMap O (KK O) (a * d + c * b) := by
    rw [map_add, ← e1, ← e2]; ring
  have hs0 : a * d + c * b ≠ 0 := by
    intro h0
    rw [h0, map_zero] at e3
    exact hxy ((mul_eq_zero.1 e3).resolve_right hbd')
  have hA := mul_ne_zero ha hd
  have hC := mul_ne_zero hc hb
  have hS := dvr_order_add_ge_min hA hC hs0
  rw [valuation_eq_of_fraction p x _ _ hA hbd e1, valuation_eq_of_fraction p y _ _ hC hbd e2, valuation_eq_of_fraction p (x + y) _ _ hs0 hbd e3]
  have hmono : ∀ m : ℕ, m ≤ dvrOrderNat (a * d + c * b) →
      (((((m : ℤ) - (dvrOrderNat (b * d) : ℤ) : ℤ) : ℚ) / (ramE p O : ℚ) : ℚ) : WithTop ℚ) ≤
      (((((dvrOrderNat (a * d + c * b) : ℤ) - (dvrOrderNat (b * d) : ℤ) : ℤ) : ℚ) / (ramE p O : ℚ) : ℚ) : WithTop ℚ) := by
    intro m hm
    rw [WithTop.coe_le_coe]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact Int.cast_le.mpr (by omega)
  rcases le_total (dvrOrderNat (a * d)) (dvrOrderNat (c * b)) with hle | hle
  · rw [min_eq_left hle] at hS
    exact min_le_of_left_le (hmono _ hS)
  · rw [min_eq_right hle] at hS
    exact min_le_of_right_le (hmono _ hS)
end Formalism.MainNotions.G.GLWeightTheory
