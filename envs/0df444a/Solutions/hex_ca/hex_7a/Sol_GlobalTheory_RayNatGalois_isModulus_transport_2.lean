-- Prove2me | solution 2 for GlobalTheory.RayNatGalois.isModulus_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T19:45:07.891825+00:00
-- url     : https://prove2.me/submissions/d9a4b2ee-ca6f-45e2-8992-3e9b857433e3

import Mathlib
import Definitions.hex_3c.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SmulCommClassGalIntegers
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_ba.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsGaloisOfIsRayFieldTop
import Definitions.hex_77.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGaloisRatComplexImageRayClassField
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_8d.hex_74.Thm_GlobalTheory_RayTopGalois_heckeIdeal_transport
import Theorems.hex_96.hex_e5.Thm_GlobalTheory_RayTopGalois_heckeVal_transport


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.NT GlobalTheory.Published GlobalTheory.RayTopGalois GlobalTheory.FieldSize
open GlobalTheory GlobalTheory.RayNatGalois
namespace GlobalTheory.RayNatGalois
theorem _root_.solution {K K' N : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Field N]
    [NumberField N] [Algebra K N] [Algebra K' N] (s : K ≃+* K')
    (hs : ∀ x, algebraMap K' N (s x) = algebraMap K N x) [IsGalois K N] [IsGalois K' N] {𝔪 : Ideal (𝓞 K)}
    {𝔪' : Ideal (𝓞 K')} (hm' : 𝔪' ≠ ⊥) (hmm : ∀ x, RingOfIntegers.mapRingEquiv s x ∈ 𝔪' ↔ x ∈ 𝔪)
    (h : ∀ χ : (N ≃ₐ[K] N) →* ℂˣ, IsModulus N χ 𝔪) (χ : (N ≃ₐ[K'] N) →* ℂˣ) : IsModulus N χ 𝔪' := by
  have hc : ∀ a : 𝓞 K, IsCoprime (Ideal.span {RingOfIntegers.mapRingEquiv s a}) 𝔪' →
      IsCoprime (Ideal.span {a}) 𝔪 := fun a H => by
    rw [Ideal.isCoprime_iff_exists] at H ⊢
    obtain ⟨i, hi, j, hj, hij⟩ := H
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hi
    obtain ⟨c, rfl⟩ := (RingOfIntegers.mapRingEquiv s).surjective c
    obtain ⟨j, rfl⟩ := (RingOfIntegers.mapRingEquiv s).surjective j
    refine ⟨c * a, Ideal.mem_span_singleton'.2 ⟨c, rfl⟩, j, (hmm j).1 hj,
      (RingOfIntegers.mapRingEquiv s).injective ?_⟩
    rw [map_add, map_mul, hij, map_one]
  refine ⟨hm', fun 𝔭 hp => ?_, fun α β hr => ?_⟩
  · obtain ⟨𝔮, rfl⟩ := (primeEquiv s).surjective 𝔭
    rw [heckeVal_transport s hs]
    refine (h _).2.1 𝔮 fun H => hp (Ideal.dvd_iff_le.2 fun x hx => ?_)
    obtain ⟨y, rfl⟩ := (RingOfIntegers.mapRingEquiv s).surjective x
    change (RingOfIntegers.mapRingEquiv s).symm (RingOfIntegers.mapRingEquiv s y) ∈ 𝔮.asIdeal
    rw [RingEquiv.symm_apply_apply]
    exact Ideal.le_of_dvd H ((hmm y).1 hx)
  · obtain ⟨a, rfl⟩ := (RingOfIntegers.mapRingEquiv s).surjective α
    obtain ⟨b, rfl⟩ := (RingOfIntegers.mapRingEquiv s).surjective β
    have ha : a ≠ 0 := fun h => hr.1 (by rw [h, map_zero])
    have hb : b ≠ 0 := fun h => hr.2.1 (by rw [h, map_zero])
    rw [heckeIdeal_transport s hs χ ha, heckeIdeal_transport s hs χ hb]
    refine (h _).2.2 a b ⟨ha, hb, hc _ hr.2.2.1, hc _ hr.2.2.2.1, (hmm _).1 ?_, fun φ => ?_⟩
    · rw [map_sub]; exact hr.2.2.2.2.1
    · have := hr.2.2.2.2.2 (φ.comp s.symm.toRingHom)
      change 0 < φ (s.symm (s a)) * φ (s.symm (s b)) at this
      rwa [s.symm_apply_apply, s.symm_apply_apply] at this
end GlobalTheory.RayNatGalois
