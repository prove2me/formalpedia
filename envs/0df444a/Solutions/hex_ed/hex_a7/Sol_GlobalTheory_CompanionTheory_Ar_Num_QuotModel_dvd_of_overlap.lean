-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.QuotModel.dvd_of_overlap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:49:32.987057+00:00
-- url     : https://prove2.me/submissions/15d3559c-21a5-4e42-8088-367a22000641

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_38.hex_f6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatFamilyLineFamZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.QuotModel
open ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles GlobalTheory.CompanionTheory.Ar.Num
variable {o : Type*} [CommRing o] {Ω : Type*} [Field Ω] [Algebra o Ω]
open Polynomial
namespace GlobalTheory.CompanionTheory.Ar.Num.QuotModel
theorem _root_.solution {t : Ω} (ht0 : t ≠ 0) (ht : Function.Injective (aeval (R := o) t)) (ϖ : o)
    (G D Z : o[X]) (m : ℕ)
    (h : t ^ m * aeval t⁻¹ G = aeval t D * (t ^ m * t) + algebraMap o Ω ϖ * aeval t Z) :
    C ϖ ∣ G := by
  set k := G.natDegree
  letI : Invertible t⁻¹ := invertibleOfNonzero (inv_ne_zero ht0)
  have hr := eval₂_reflect_mul_pow (algebraMap o Ω) t⁻¹ k G le_rfl
  rw [invOf_eq_inv, inv_inv, ← aeval_def, ← aeval_def] at hr
  have hp : reflect k G * X ^ m = D * X ^ (m + k + 1) + C ϖ * (Z * X ^ k) := by
    apply ht
    simp only [map_mul, map_add, map_pow, aeval_X, aeval_C]
    have : aeval t (reflect k G) = aeval t⁻¹ G * t ^ k := by
      rw [← hr, mul_assoc, ← mul_pow, inv_mul_cancel₀ ht0, one_pow, mul_one]
    rw [this]
    linear_combination t ^ k * h
  rw [C_dvd_iff_dvd_coeff]
  intro i
  by_cases hi : i ≤ k
  · have := congrArg (fun P => coeff P (k - i + m)) hp
    simp only [coeff_mul_X_pow, coeff_add, coeff_C_mul, coeff_reflect] at this
    rw [coeff_mul_X_pow', if_neg (by omega), zero_add, revAt_le (by omega),
      show k - (k - i) = i by omega] at this
    exact ⟨_, this⟩
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    exact dvd_zero _
end GlobalTheory.CompanionTheory.Ar.Num.QuotModel
