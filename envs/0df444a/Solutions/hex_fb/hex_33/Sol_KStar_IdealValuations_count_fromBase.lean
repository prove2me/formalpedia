-- Prove2me | solution 1 for KStar.IdealValuations.count_fromBase
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:36:16.138131+00:00
-- url     : https://prove2.me/submissions/f493d33a-0a2b-4975-afbc-22528f25b60e

import Definitions.hex_24.hex_15.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_ResidueUnit
import Mathlib
import Definitions.hex_bf.hex_9c.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_ConjCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField NumberField.IsCMField NumberField.Units IsDedekindDomain
open scoped nonZeroDivisors
namespace KStar.IdealValuations
variable {K : Type*} [Field K] [NumberField K] [IsCMField K]
private theorem count_coe_map_conj (v : HeightOneSpectrum (𝓞 K)) (J : Ideal (𝓞 K)) :
    FractionalIdeal.count K v
        ((J.map (ringOfIntegersComplexConj K).toRingEquiv : Ideal (𝓞 K)) :
          FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.count K (conjPrime v) (J : FractionalIdeal (𝓞 K)⁰ K) := by
  classical
  set c := (ringOfIntegersComplexConj K).toRingEquiv with hc
  rcases eq_or_ne J 0 with rfl | hJ
  · simp [FractionalIdeal.count_zero]
  have hJ' : J.map c ≠ 0 := by
    intro h
    exact hJ ((Ideal.map_eq_bot_iff_of_injective c.injective).mp h)
  rw [FractionalIdeal.count_coe K v hJ', FractionalIdeal.count_coe K _ hJ]
  congr 1
  refine eq_of_forall_le_iff fun n => ?_
  rw [← Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr hJ') v.associates_irreducible,
    ← Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr hJ)
      (conjPrime v).associates_irreducible,
    ← Associates.mk_pow, ← Associates.mk_pow, Associates.mk_le_mk_iff_dvd,
    Associates.mk_le_mk_iff_dvd, Ideal.dvd_iff_le, Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap]
  have h1 : (conjPrime v).asIdeal = v.asIdeal.comap c := rfl
  rw [h1, ← Ideal.map_symm, ← Ideal.map_symm, Ideal.map_pow]
end KStar.IdealValuations
end

set_option autoImplicit false
open NumberField NumberField.IsCMField NumberField.Units IsDedekindDomain
open scoped nonZeroDivisors
open KStar KStar.IdealValuations
variable {K : Type*} [Field K] [NumberField K] [IsCMField K]
namespace KStar.IdealValuations
theorem _root_.solution (v : HeightOneSpectrum (𝓞 K)) {b : IdealGroup K} (hb : b ∈ fromBase K) :
    FractionalIdeal.count K v (b : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.count K (conjPrime v) (b : FractionalIdeal (𝓞 K)⁰ K) := by
  obtain ⟨I, hI⟩ := hb
  obtain ⟨d, J, hd, hIJ⟩ := FractionalIdeal.exists_eq_spanSingleton_mul
    (I : FractionalIdeal (𝓞 (maximalRealSubfield K))⁰ (maximalRealSubfield K))
  have hbI : (b : FractionalIdeal (𝓞 K)⁰ K) = FractionalIdeal.extendedHom K (𝓞 K)
      (I : FractionalIdeal (𝓞 (maximalRealSubfield K))⁰ (maximalRealSubfield K)) := by
    rw [← hI]; rfl
  have hd1 : (FractionalIdeal.spanSingleton (𝓞 (maximalRealSubfield K))⁰
      (algebraMap _ (maximalRealSubfield K) d)⁻¹) =
      ((Ideal.span {d} : Ideal (𝓞 (maximalRealSubfield K))) :
        FractionalIdeal (𝓞 (maximalRealSubfield K))⁰ (maximalRealSubfield K))⁻¹ := by
    rw [FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.spanSingleton_inv]
  have key : ∀ A : Ideal (𝓞 (maximalRealSubfield K)),
      FractionalIdeal.count K v ((A.map (algebraMap _ (𝓞 K)) : Ideal (𝓞 K)) :
        FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.count K (conjPrime v) ((A.map (algebraMap _ (𝓞 K)) : Ideal (𝓞 K)) :
        FractionalIdeal (𝓞 K)⁰ K) := by
    intro A
    rw [← count_coe_map_conj]
    congr 2
    have : ((ringOfIntegersComplexConj K).toRingEquiv : 𝓞 K →+* 𝓞 K).comp
        (algebraMap (𝓞 (maximalRealSubfield K)) (𝓞 K)) = algebraMap _ _ := by
      ext1 x
      exact (ringOfIntegersComplexConj K).commutes x
    conv_lhs => rw [← this, ← Ideal.map_map]
    rfl
  rw [hIJ, hd1, map_mul, map_inv₀, FractionalIdeal.extendedHom_coeIdeal_eq_map,
    FractionalIdeal.extendedHom_coeIdeal_eq_map] at hbI
  have hb0 := b.ne_zero
  rw [hbI] at hb0 ⊢
  rw [FractionalIdeal.count_mul K _ (left_ne_zero_of_mul hb0) (right_ne_zero_of_mul hb0),
    FractionalIdeal.count_mul K _ (left_ne_zero_of_mul hb0) (right_ne_zero_of_mul hb0),
    FractionalIdeal.count_inv, FractionalIdeal.count_inv, key, key]
end KStar.IdealValuations
