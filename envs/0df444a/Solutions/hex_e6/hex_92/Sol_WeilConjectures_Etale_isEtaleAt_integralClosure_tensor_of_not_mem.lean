-- Prove2me | solution 1 for WeilConjectures.Etale.isEtaleAt_integralClosure_tensor_of_not_mem
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:55:15.55264+00:00
-- url     : https://prove2.me/submissions/5171fa0f-01e7-45d5-83ab-54ac508dcf9d

import Mathlib
import Theorems.hex_35.hex_7c.Thm_WeilConjectures_Etale_exists_eq_of_isIntegral_localization_of_normal
import Theorems.hex_28.hex_da.Thm_WeilConjectures_Etale_isEtaleAt_integralClosure_of_formallyEtale_localization
import Theorems.hex_db.hex_b5.Thm_WeilConjectures_Etale_isEtaleAt_tensor_of_isEtaleAt
import Theorems.hex_dd.hex_0c.Thm_WeilConjectures_Etale_isLocalization_integralClosure_of_isIntegral
import Theorems.hex_29.hex_26.Thm_Algebra_Etale_isDomain_and_isIntegrallyClosed_of_isLocalization_atPrime

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isEtaleAt_integralClosure_tensor_of_not_mem`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open scoped nonZeroDivisors TensorProduct

namespace WeilConjectures.Etale

/-- Base change of the normalization stays étale off a divisor -/
theorem _root_.solution (A B BF E B₂ : Type) [CommRing A] [IsDomain A]
    [CommRing B] [Algebra A B] [CommRing BF] [Algebra B BF]
    [IsLocalization (Algebra.algebraMapSubmonoid B A⁰) BF]
    [CommRing E] [Algebra B E] [Algebra BF E] [IsScalarTower B BF E] [Module.Finite BF E]
    [Algebra.Etale BF E] [Module.Finite B (integralClosure B E)]
    [CommRing B₂] [IsDomain B₂] [IsNoetherianRing B₂] [IsIntegrallyClosed B₂] [Algebra B B₂]
    [Algebra A B₂] [IsScalarTower A B B₂] [FaithfulSMul A B₂] (f : A) (hf0 : f ≠ 0)
    (hf : ∀ (P : Ideal (integralClosure B E)) [P.IsPrime],
      algebraMap B (integralClosure B E) (algebraMap A B f) ∉ P → Algebra.IsEtaleAt B P)
    (Q : Ideal (integralClosure B₂ (B₂ ⊗[B] E))) [Q.IsPrime]
    (hQ : algebraMap B₂ (integralClosure B₂ (B₂ ⊗[B] E)) (algebraMap A B₂ f) ∉ Q) :
    Algebra.IsEtaleAt B₂ Q := by
  classical
  set g : B₂ := algebraMap A B₂ f with hg
  have hg0 : g ≠ 0 := fun h ↦ hf0 (FaithfulSMul.algebraMap_injective A B₂ (h.trans (map_zero _).symm))
  have hpow : Submonoid.powers g ≤ B₂⁰ := Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hg0)
  let B₂f := Localization.Away g
  haveI : IsDomain B₂f := IsLocalization.isDomain_localization hpow
  haveI : IsIntegrallyClosed B₂f :=
    isIntegrallyClosed_of_isLocalization (R := B₂) (S := B₂f) (Submonoid.powers g) hpow
  haveI : IsNoetherianRing B₂f := IsLocalization.isNoetherianRing (R := B₂) (Submonoid.powers g) B₂f
    inferInstance
  set C₁ := integralClosure B E
  set Y := B₂ ⊗[B] E
  let Yₘ := B₂f ⊗[B] E

  let χ : Y →ₐ[B] Yₘ := Algebra.TensorProduct.map (IsScalarTower.toAlgHom B B₂ B₂f) (AlgHom.id B E)
  letI : Algebra Y Yₘ := χ.toRingHom.toAlgebra
  haveI : IsScalarTower B₂ Y Yₘ := IsScalarTower.of_algebraMap_eq fun b ↦ by
    change algebraMap B₂ Yₘ b = χ (b ⊗ₜ[B] 1)
    rfl
  haveI hYloc : IsLocalization (Algebra.algebraMapSubmonoid Y (Submonoid.powers g)) Yₘ :=
    IsLocalization.tensorProduct_tensorProduct B E (Submonoid.powers g) B₂f (by
      ext x
      change χ (1 ⊗ₜ x) = 1 ⊗ₜ x
      rw [Algebra.TensorProduct.map_tmul, map_one]
      rfl)
  haveI : IsScalarTower B₂ B₂f Yₘ := inferInstance

  let D := B₂f ⊗[B] C₁
  haveI : Module.Finite B₂f D := inferInstance
  haveI : Algebra.FinitePresentation B₂f D :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have hDet : Algebra.Etale B₂f D := by
    rw [← Algebra.etaleLocus_eq_univ_iff_etale]
    ext P
    simp only [Set.mem_univ, iff_true]
    refine Algebra.mem_etaleLocus_iff.mpr (isEtaleAt_tensor_of_isEtaleAt B B₂f C₁ P.asIdeal
      (hf _ fun hfP ↦ ?_))
    have hunit : IsUnit (Algebra.TensorProduct.includeRight (R := B) (A := B₂f) (B := C₁)
        (algebraMap B C₁ (algebraMap A B f))) := by
      have : Algebra.TensorProduct.includeRight (R := B) (A := B₂f) (B := C₁)
          (algebraMap B C₁ (algebraMap A B f)) = algebraMap B₂f D (algebraMap A B₂f f) := by
        rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply A B D,
          IsScalarTower.algebraMap_apply A B₂f D]
      have hu : IsUnit (algebraMap A B₂f f) := by
        rw [IsScalarTower.algebraMap_apply A B₂ B₂f]
        exact IsLocalization.Away.algebraMap_isUnit g
      rw [this]
      exact hu.map _
    exact P.2.ne_top (Ideal.eq_top_of_isUnit_mem _ hfP hunit)
  haveI := hDet

  set S := Algebra.algebraMapSubmonoid B A⁰
  haveI hEloc : IsLocalization (Algebra.algebraMapSubmonoid C₁ S) E :=
    isLocalization_integralClosure_of_isIntegral (R := B) (Rₘ := BF) (D := E) S
  let φ : D →ₐ[B₂f] Yₘ := Algebra.TensorProduct.map (AlgHom.id B₂f B₂f)
    (IsScalarTower.toAlgHom B C₁ E)
  letI : Algebra D Yₘ := φ.toRingHom.toAlgebra
  haveI : IsScalarTower B₂f D Yₘ := IsScalarTower.of_algebraMap_eq fun t ↦ (φ.commutes t).symm
  haveI hDloc : IsLocalization ((Algebra.algebraMapSubmonoid C₁ S).map
      (Algebra.TensorProduct.includeRight (R := B) (A := B₂f) (B := C₁))) Yₘ :=
    IsLocalization.tensorProduct_tensorProduct_right B B₂f _ E (by ext c; rfl)

  have hN : (Algebra.algebraMapSubmonoid C₁ S).map
      (Algebra.TensorProduct.includeRight (R := B) (A := B₂f) (B := C₁)) ≤ D⁰ := by
    rintro _ ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩
    have heq : Algebra.TensorProduct.includeRight (R := B) (A := B₂f) (B := C₁)
        (algebraMap B C₁ (algebraMap A B a)) = algebraMap B₂f D (algebraMap A B₂f a) := by
      rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply A B D,
        IsScalarTower.algebraMap_apply A B₂f D]
    have ha0 : algebraMap A B₂f a ≠ 0 := by
      rw [IsScalarTower.algebraMap_apply A B₂ B₂f]
      refine fun h ↦ nonZeroDivisors.ne_zero ha ?_
      have h2 := (IsLocalization.injective B₂f hpow) (h.trans (map_zero _).symm)
      exact FaithfulSMul.algebraMap_injective A B₂ (h2.trans (map_zero _).symm)
    have hreg : IsSMulRegular D (algebraMap A B₂f a) :=
      (Module.IsTorsionFree.isSMulRegular (R := B₂f) (M := D))
        (isRegular_iff_mem_nonZeroDivisors.mpr (mem_nonZeroDivisors_of_ne_zero ha0))
    change Algebra.TensorProduct.includeRight (R := B) (A := B₂f) (B := C₁)
      (algebraMap B C₁ (algebraMap A B a)) ∈ D⁰
    rw [heq, mem_nonZeroDivisors_iff]
    refine ⟨fun z hz ↦ hreg ?_, fun z hz ↦ hreg ?_⟩
    · show algebraMap A B₂f a • z = algebraMap A B₂f a • (0 : D)
      rw [smul_zero]
      exact (Algebra.smul_def _ z).trans hz
    · show algebraMap A B₂f a • z = algebraMap A B₂f a • (0 : D)
      rw [smul_zero]
      exact (Algebra.smul_def _ z).trans (by rw [mul_comm]; exact hz)
  have hnorm : ∀ (P : Ideal D) [P.IsMaximal],
      IsDomain (Localization.AtPrime P) ∧ IsIntegrallyClosed (Localization.AtPrime P) :=
    fun P _ ↦ Algebra.Etale.isDomain_and_isIntegrallyClosed_of_isLocalization_atPrime B₂f D P
      (Localization.AtPrime P)
  have hinj : Function.Injective φ := IsLocalization.injective Yₘ hN
  have hrange : φ.range = integralClosure B₂f Yₘ := by
    refine le_antisymm ?_ fun t ht ↦ ?_
    · rintro _ ⟨s, rfl⟩
      exact (Algebra.IsIntegral.isIntegral (R := B₂f) s).map φ
    · obtain ⟨s, hs⟩ := exists_eq_of_isIntegral_localization_of_normal _ hN hnorm t ht.tower_top
      exact ⟨s, hs⟩
  let e : D ≃ₐ[B₂f] integralClosure B₂f Yₘ :=
    (AlgEquiv.ofInjective φ hinj).trans (Subalgebra.equivOfEq _ _ hrange)
  have het : Algebra.FormallyEtale B₂f (integralClosure B₂f Yₘ) := Algebra.FormallyEtale.of_equiv e
  refine isEtaleAt_integralClosure_of_formallyEtale_localization (Submonoid.powers g) het Q ?_
  rw [Set.disjoint_left]
  rintro _ hx ⟨_, ⟨k, rfl⟩, rfl⟩
  rw [map_pow] at hx
  exact hQ ((‹Q.IsPrime›).mem_of_pow_mem k hx)

end WeilConjectures.Etale
end

end
