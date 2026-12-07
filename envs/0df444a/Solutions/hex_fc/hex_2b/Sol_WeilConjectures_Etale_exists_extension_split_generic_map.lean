-- Prove2me | solution 1 for WeilConjectures.Etale.exists_extension_split_generic_map
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:40:51.096236+00:00
-- url     : https://prove2.me/submissions/63ff2b7f-115a-4136-bd47-83f87283c991

import Mathlib
import Theorems.hex_da.hex_57.Thm_PrimeSpectrum_height_ge_two_of_finite_integral_preimage
import Theorems.hex_65.hex_60.Thm_WeilConjectures_PoincareDuality_AcycLocal_isDomain_tHens
import Theorems.hex_39.hex_01.Thm_WeilConjectures_PoincareDuality_AcycLocal_tBase_flat
import Theorems.hex_22.hex_73.Thm_WeilConjectures_Etale_exists_kummer_extension_etale_codim_two
import Theorems.hex_a2.hex_12.Thm_WeilConjectures_Etale_exists_splitting_field_of_generic_etale
import Theorems.hex_cf.hex_f9.Thm_WeilConjectures_Etale_normalization_and_tHens_tensor_normal
import Theorems.hex_32.hex_75.Thm_WeilConjectures_Etale_tHens_tensor_equiv_henselianOrigin
import Theorems.hex_5e.hex_89.Thm_WeilConjectures_Etale_etale_fiber_of_isEtaleAt
import Theorems.hex_34.hex_b4.Thm_WeilConjectures_Etale_exists_ringHom_of_integralClosure
import Theorems.hex_20.hex_07.Thm_WeilConjectures_Etale_exists_tHens_eval
import Theorems.hex_ec.hex_fa.Thm_WeilConjectures_Etale_isEtaleAt_baseChange_originalOpen
import Theorems.hex_7f.hex_ba.Thm_WeilConjectures_Etale_nontrivial_field_tensor

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_extension_split_generic_map`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private WeilConjectures.Etale.etaleProperty WeilConjectures.Etale.etale_right_of_comp from Definitions.hex_23.hex_a2.Def_FiniteFields_Etale_AlgebraicHenselization

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.Etale
open private etaleProperty etale_right_of_comp from Definitions.hex_23.hex_a2.Def_FiniteFields_Etale_AlgebraicHenselization

universe u

private instance instSolutionAux1 : etaleProperty.IsStableUnderComposition where
  comp_mem f g hf hg := RingHom.Etale.stableUnderComposition f.hom g.hom hf hg

private instance instSolutionAux2 : etaleProperty.IsStableUnderCobaseChange :=
  RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr
    RingHom.Etale.isStableUnderBaseChange

private instance instSolutionAux3 : etaleProperty.ContainsIdentities where
  id_mem X := RingHom.Etale.containsIdentities X

private instance instSolutionAux4 : etaleProperty.HasOfPrecompProperty etaleProperty where
  of_precomp f g hf hfg := etale_right_of_comp f.hom g.hom hf hfg

variable {A C : Type u} [CommRing A] [CommRing C]

variable {D : Type u} [CommRing D]

variable {B : Type u} [CommRing B]

end WeilConjectures.Etale
end

end

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial IsLocalRing AlgebraicGeometry
open scoped TensorProduct nonZeroDivisors
open WeilConjectures.PoincareDuality.AcycLocal WeilConjectures.Etale.Henselization
open WeilConjectures.Etale.FormalCoverTrivializations

namespace WeilConjectures.Etale

private theorem bot_mem_of_codim_two {A : Type} [CommRing A] [IsDomain A]
    {V : TopologicalSpace.Opens (PrimeSpectrum A)} (hV : PrimeSpectrum.ComplementCodimAtLeastTwo V) :
    (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A) ∈ V := by
  by_contra h
  have h2 := hV _ h
  rw [Ideal.height_bot] at h2
  exact absurd h2 (by norm_num)

private theorem nontrivial_tensor_integralClosure (H B₂ BF E F₃ : Type) [CommRing H] [CommRing B₂]
    [CommRing BF] [IsDomain BF] [CommRing E] [IsDomain E] [Field F₃] [Algebra H B₂]
    [Algebra B₂ F₃] [Algebra H F₃] [IsScalarTower H B₂ F₃] [Algebra H BF] [Algebra BF F₃]
    [IsScalarTower H BF F₃] [Algebra BF E] [Algebra H E] [IsScalarTower H BF E]
    [Module.Finite BF E] [Module.Flat BF E] :
    Nontrivial (F₃ ⊗[B₂] integralClosure B₂ (B₂ ⊗[H] E)) := by
  haveI := WeilConjectures.Etale.nontrivial_field_tensor BF E F₃
  haveI : TensorProduct.CompatibleSMul BF H F₃ E := TensorProduct.CompatibleSMul.isScalarTower
  let f₁ : F₃ ⊗[B₂] integralClosure B₂ (B₂ ⊗[H] E) →ₐ[F₃] F₃ ⊗[B₂] (B₂ ⊗[H] E) :=
    Algebra.TensorProduct.map (AlgHom.id F₃ F₃) (integralClosure B₂ (B₂ ⊗[H] E)).val
  let f₂ : F₃ ⊗[B₂] (B₂ ⊗[H] E) ≃ₐ[F₃] F₃ ⊗[H] E :=
    Algebra.TensorProduct.cancelBaseChange H B₂ F₃ F₃ E
  let f₃ : F₃ ⊗[H] E →ₐ[H] F₃ ⊗[BF] E := Algebra.TensorProduct.mapOfCompatibleSMul BF H H F₃ E
  exact (f₃.toRingHom.comp (f₂.toRingHom.comp f₁.toRingHom)).domain_nontrivial

set_option maxHeartbeats 300000 in

/-- After a finite separable extension, the cover extends and splits at level zero -/
theorem _root_.solution
    (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    [HenselianLocalRing A] [IsSepClosed (ResidueField A)]
    (F : Type) [Field F] [Algebra A F] [IsFractionRing A F]
    (BF : Type) [CommRing BF] [Algebra (THens A (maximalIdeal A)) BF]
    [IsLocalization (A⁰.map (tBase A (maximalIdeal A))) BF]
    (E : Type) [CommRing E] [IsDomain E] [Algebra BF E] [Module.Finite BF E] [Algebra.Etale BF E]
    [Algebra (THens A (maximalIdeal A)) E] [IsScalarTower (THens A (maximalIdeal A)) BF E]
    (K L : Type) [Field K] [Field L] [Algebra BF K] [IsFractionRing BF K] [Algebra E L]
    [IsFractionRing E L] [Algebra K L] [Algebra BF L] [IsScalarTower BF K L] [IsScalarTower BF E L]
    [IsGalois K L] [FiniteDimensional K L] (hm : IsUnit ((Module.finrank K L : ℕ) : A)) :
    letI : Algebra A (THens A (maximalIdeal A)) := (tBase A (maximalIdeal A)).toAlgebra
    ∃ (F₃ : Type) (_ : Field F₃) (_ : Algebra F F₃) (_ : Algebra A F₃)
      (_ : IsScalarTower A F F₃), FiniteDimensional F F₃ ∧ Algebra.IsSeparable F F₃ ∧
    ∃ (A₃ : Type) (_ : CommRing A₃) (_ : IsDomain A₃) (_ : Algebra A A₃) (_ : Algebra A₃ F₃)
      (_ : IsScalarTower A A₃ F₃) (_ : IsFractionRing A₃ F₃),
      Module.Finite A A₃ ∧ IsNoetherianRing A₃ ∧ IsIntegrallyClosed A₃ ∧
    ∃ (_ : HenselianLocalRing A₃), IsSepClosed (ResidueField A₃) ∧
    ∃ V₃ : TopologicalSpace.Opens (PrimeSpectrum A₃), PrimeSpectrum.ComplementCodimAtLeastTwo V₃ ∧
    ∃ (C₃ : Type) (_ : CommRing C₃) (_ : Algebra (henselianOrigin A₃) C₃),
      Module.Finite (henselianOrigin A₃) C₃ ∧ Algebra.FinitePresentation (henselianOrigin A₃) C₃ ∧
      (∀ (Q : Ideal C₃) [hQ : Q.IsPrime],
        (Spec.map (CommRingCat.ofHom (algebraMap (henselianOrigin A₃) C₃))) ⟨Q, hQ⟩ ∈
          originalOpen A₃ V₃ → Algebra.IsEtaleAt (henselianOrigin A₃) Q) ∧
    ∃ (_ : Algebra (henselianOrigin A₃) F₃) (_ : IsScalarTower A₃ (henselianOrigin A₃) F₃),
      henselianPowerIdeal A₃ (0 + 1) ≤ RingHom.ker (algebraMap (henselianOrigin A₃) F₃) ∧
    ∃ r : ℕ, r ≠ 0 ∧ Nonempty ((F₃ ⊗[henselianOrigin A₃] C₃) ≃ₐ[F₃] (Fin r → F₃)) ∧
    ∃ e₃ : THens A (maximalIdeal A) ⊗[A] A₃ ≃+* henselianOrigin A₃,
      (∀ a : A₃, e₃ (1 ⊗ₜ a) = algebraMap A₃ (henselianOrigin A₃) a) ∧
      ∀ (T : Type) [CommRing T] (κ : C₃ →+* T),
        (∀ a : A, a ≠ 0 → IsUnit (κ (algebraMap (henselianOrigin A₃) C₃
          (algebraMap A₃ (henselianOrigin A₃) (algebraMap A A₃ a))))) →
        ∃ χ : E →+* T, ∀ h : THens A (maximalIdeal A),
          χ (algebraMap (THens A (maximalIdeal A)) E h) =
            κ (algebraMap (henselianOrigin A₃) C₃ (e₃ (h ⊗ₜ 1))) := by
  classical
  letI : Algebra A (THens A (maximalIdeal A)) := (tBase A (maximalIdeal A)).toAlgebra
  set H := THens A (maximalIdeal A)

  obtain ⟨F₂, _, _, _, _, hfd₂, hsep₂, A₂, _, _, _, _, _, hfinA₂, hnoethA₂, hnormA₂, hdomA₂,
    -, hdomB₂, hnoethB₂, hnormB₂, hCfin, V₂, hV₂, hV₂et⟩ :=
    exists_kummer_extension_etale_codim_two A F BF E K L hm
  haveI := hdomA₂
  haveI := hdomB₂
  haveI := hnoethB₂
  haveI := hnormA₂
  set B₂ := H ⊗[A] A₂
  set Y := B₂ ⊗[H] E
  set Cl := integralClosure B₂ Y
  haveI := hCfin
  haveI : Algebra.FinitePresentation B₂ Cl :=
    (Algebra.FinitePresentation.of_finiteType (R := B₂) (A := Cl)).mp inferInstance

  have hinjA₂ : Function.Injective (algebraMap A₂ F₂) :=
    IsIntegralClosure.algebraMap_injective A₂ A F₂

  obtain ⟨ev, hev⟩ := WeilConjectures.Etale.exists_tHens_eval A
  have hevA : ∀ a : A, ev (algebraMap A H a) = a := fun a ↦ by
    change ev (algebraMap A[X] H (Polynomial.C a)) = a
    rw [hev, eval_C]
  let evH₂ : H →ₐ[A] A₂ :=
    { (algebraMap A A₂).comp ev with
      commutes' := fun a ↦ by
        change algebraMap A A₂ (ev (algebraMap A H a)) = _
        rw [hevA] }
  let ev₂ : B₂ →ₐ[A] A₂ := Algebra.TensorProduct.lift evH₂ (AlgHom.id A A₂)
    fun _ _ ↦ Commute.all _ _
  letI : Algebra B₂ F₂ := ((algebraMap A₂ F₂).comp ev₂.toRingHom).toAlgebra
  have hev₂ : ∀ (h : H) (a : A₂), algebraMap B₂ F₂ (h ⊗ₜ a) =
      algebraMap A₂ F₂ (algebraMap A A₂ (ev h) * a) := fun h a ↦ by
    change algebraMap A₂ F₂ (ev₂ (h ⊗ₜ a)) = _
    rw [Algebra.TensorProduct.lift_tmul]
    rfl

  haveI hetF₂ : Algebra.Etale F₂ (F₂ ⊗[B₂] Cl) := WeilConjectures.Etale.etale_fiber_of_isEtaleAt B₂ Cl F₂ fun Q _ hQ ↦ by
    refine hV₂et Q ?_
    convert bot_mem_of_codim_two hV₂ using 1
    apply PrimeSpectrum.ext
    change Ideal.comap ((algebraMap B₂ Cl).comp
      (Algebra.TensorProduct.includeRight (R := A) (A := H) (B := A₂)).toRingHom) Q = ⊥
    rw [← Ideal.comap_comap, hQ]
    ext a
    rw [Ideal.mem_comap, RingHom.mem_ker, Ideal.mem_bot]
    change algebraMap B₂ F₂ ((1 : H) ⊗ₜ a) = 0 ↔ a = 0
    rw [hev₂, map_one, map_one, one_mul, map_eq_zero_iff _ hinjA₂]

  obtain ⟨F₃, _, _, _, _, _, _, hfd₃, hsep₃, r, ⟨eF₃⟩⟩ :=
    exists_splitting_field_of_generic_etale F F₂ B₂ Cl
  letI : Algebra A F₃ := ((algebraMap F F₃).comp (algebraMap A F)).toAlgebra
  haveI : IsScalarTower A F F₃ := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower A F₂ F₃ := IsScalarTower.of_algebraMap_eq fun a ↦ by
    rw [IsScalarTower.algebraMap_apply A F F₂, ← IsScalarTower.algebraMap_apply F F₂ F₃]
    rfl
  have hinjA : Function.Injective (algebraMap A F₃) := by
    change Function.Injective ((algebraMap F F₃).comp (algebraMap A F))
    exact (algebraMap F F₃).injective.comp (IsFractionRing.injective A F)
  have hA₂F₃ : ∀ x : A, algebraMap F₂ F₃ (algebraMap A₂ F₂ (algebraMap A A₂ x)) =
      algebraMap A F₃ x := fun x ↦ by
    rw [← IsScalarTower.algebraMap_apply A A₂ F₂, ← IsScalarTower.algebraMap_apply A F₂ F₃]

  obtain ⟨hfinA₃, hnoethA₃, hnormA₃, hH₃, hsc₃, -, -, -⟩ := normalization_and_tHens_tensor_normal A F F₃
  letI := hH₃
  set A₃ := integralClosure A F₃
  haveI hfr₃ : IsFractionRing A₃ F₃ := integralClosure.isFractionRing_of_finite_extension F F₃
  have hint₂ : ∀ a : A₂, algebraMap F₂ F₃ (algebraMap A₂ F₂ a) ∈ (integralClosure A F₃).toSubring :=
    fun a ↦ (IsIntegralClosure.isIntegral A F₂ a).map
      ((IsScalarTower.toAlgHom A F₂ F₃).comp (IsScalarTower.toAlgHom A A₂ F₂))
  let ι₂₃ : A₂ →+* A₃ := ((algebraMap F₂ F₃).comp (algebraMap A₂ F₂)).codRestrict
    (integralClosure A F₃).toSubring hint₂
  letI : Algebra A₂ A₃ := ι₂₃.toAlgebra
  haveI : IsScalarTower A A₂ A₃ := IsScalarTower.of_algebraMap_eq fun a ↦ Subtype.ext (by
    change algebraMap A F₃ a = algebraMap F₂ F₃ (algebraMap A₂ F₂ (algebraMap A A₂ a))
    rw [hA₂F₃])
  haveI : Module.Finite A₂ A₃ := Module.Finite.of_restrictScalars_finite A A₂ A₃
  haveI : FaithfulSMul A₂ A₃ := (faithfulSMul_iff_algebraMap_injective A₂ A₃).mpr fun x y hxy ↦
    hinjA₂ ((algebraMap F₂ F₃).injective (congrArg Subtype.val hxy))

  let V₃ : TopologicalSpace.Opens (PrimeSpectrum A₃) :=
    ⟨PrimeSpectrum.comap (algebraMap A₂ A₃) ⁻¹' V₂,
      V₂.isOpen.preimage (PrimeSpectrum.continuous_comap (algebraMap A₂ A₃))⟩
  have hV₃ : PrimeSpectrum.ComplementCodimAtLeastTwo V₃ := fun q hq ↦
    PrimeSpectrum.height_ge_two_of_finite_integral_preimage A₂ A₃
      ((V₂ : Set (PrimeSpectrum A₂))ᶜ) (fun p hp ↦ hV₂ p hp) q hq

  obtain ⟨e₃, he₃, hp₃⟩ := tHens_tensor_equiv_henselianOrigin A A₃
  set hO₃ := henselianOrigin A₃
  let ι₂₃A : A₂ →ₐ[A] A₃ := IsScalarTower.toAlgHom A A₂ A₃
  let μ : B₂ →ₐ[A] H ⊗[A] A₃ := Algebra.TensorProduct.map (AlgHom.id A H) ι₂₃A
  let β : B₂ →+* hO₃ := e₃.toRingHom.comp μ.toRingHom
  letI : Algebra B₂ hO₃ := β.toAlgebra
  set C₃ := hO₃ ⊗[B₂] Cl
  haveI hfpC₃ : Algebra.FinitePresentation hO₃ C₃ :=
    Algebra.FinitePresentation.baseChange (R := B₂) (A := Cl) hO₃

  let evH₃ : H →ₐ[A] F₃ :=
    { (algebraMap A F₃).comp ev with
      commutes' := fun a ↦ by
        change algebraMap A F₃ (ev (algebraMap A H a)) = _
        rw [hevA] }
  let ev₃ : H ⊗[A] A₃ →+* F₃ := (Algebra.TensorProduct.lift evH₃ (IsScalarTower.toAlgHom A A₃ F₃)
    fun _ _ ↦ Commute.all _ _).toRingHom
  have hev₃ : ∀ (h : H) (a : A₃), ev₃ (h ⊗ₜ a) = algebraMap A F₃ (ev h) * algebraMap A₃ F₃ a :=
    fun h a ↦ by
      change Algebra.TensorProduct.lift evH₃ (IsScalarTower.toAlgHom A A₃ F₃) _ (h ⊗ₜ a) = _
      rw [Algebra.TensorProduct.lift_tmul]
      rfl
  let ψ₃ : hO₃ →+* F₃ := ev₃.comp e₃.symm.toRingHom
  letI : Algebra hO₃ F₃ := ψ₃.toAlgebra
  have hψ₃ : ∀ z, algebraMap hO₃ F₃ (e₃ z) = ev₃ z := fun z ↦ by
    change ev₃ (e₃.symm (e₃ z)) = _
    rw [e₃.symm_apply_apply]
  haveI h₃tower : IsScalarTower A₃ hO₃ F₃ := IsScalarTower.of_algebraMap_eq fun a ↦ by
    rw [← he₃, hψ₃, hev₃, map_one, map_one, one_mul]
  have hker : henselianPowerIdeal A₃ (0 + 1) ≤ RingHom.ker (algebraMap hO₃ F₃) := by
    rw [henselianPowerIdeal, polynomialPowerIdeal, Ideal.map_le_iff_le_comap, Ideal.span_le,
      Set.singleton_subset_iff]
    change algebraMap A₃[X] hO₃ (X ^ (0 + 1)) ∈ RingHom.ker (algebraMap hO₃ F₃)
    have h1 : algebraMap A₃[X] hO₃ (X ^ (0 + 1)) =
        e₃ (algebraMap A[X] H (X ^ (0 + 1)) ⊗ₜ 1) := by
      rw [hp₃, Polynomial.map_pow, Polynomial.map_X]
    rw [h1, RingHom.mem_ker, hψ₃, hev₃, hev, map_one, mul_one]
    simp

  haveI : IsScalarTower B₂ hO₃ F₃ := IsScalarTower.of_algebraMap_eq fun b ↦ by
    change algebraMap B₂ F₃ b = algebraMap hO₃ F₃ (e₃ (μ b))
    rw [hψ₃]
    induction b using TensorProduct.induction_on with
    | zero => simp
    | tmul h a =>
      rw [IsScalarTower.algebraMap_apply B₂ F₂ F₃, hev₂]
      change _ = ev₃ (h ⊗ₜ ι₂₃A a)
      rw [hev₃, map_mul, map_mul, hA₂F₃]
      rfl
    | add x y hx hy => rw [map_add, hx, hy, map_add, map_add]
  let eS : (F₃ ⊗[hO₃] C₃) ≃ₐ[F₃] (Fin r → F₃) :=
    (Algebra.TensorProduct.cancelBaseChange B₂ hO₃ F₃ F₃ Cl).trans eF₃

  letI : Algebra H F₃ := ((algebraMap B₂ F₃).comp (algebraMap H B₂)).toAlgebra
  haveI : IsScalarTower H B₂ F₃ := IsScalarTower.of_algebraMap_eq' rfl
  have hHF₃ : ∀ a : A, algebraMap H F₃ (algebraMap A H a) = algebraMap A F₃ a := fun a ↦ by
    change algebraMap B₂ F₃ (algebraMap A H a ⊗ₜ 1) = _
    rw [IsScalarTower.algebraMap_apply B₂ F₂ F₃, hev₂, hevA, mul_one, hA₂F₃]
  haveI hlocBF : IsLocalization (Algebra.algebraMapSubmonoid H A⁰) BF := ‹_›
  let σ : BF →+* F₃ := IsLocalization.lift (M := Algebra.algebraMapSubmonoid H A⁰) (S := BF)
    (g := algebraMap H F₃) (fun ⟨_, ⟨a, ha, rfl⟩⟩ ↦ by
      rw [hHF₃]
      exact (map_ne_zero_iff _ hinjA |>.mpr (nonZeroDivisors.ne_zero ha)).isUnit)
  letI : Algebra BF F₃ := σ.toAlgebra
  haveI : IsScalarTower H BF F₃ := IsScalarTower.of_algebraMap_eq fun h ↦
    (IsLocalization.lift_eq (M := Algebra.algebraMapSubmonoid H A⁰) (S := BF) _ h).symm
  have hr : r ≠ 0 := by
    rintro rfl
    haveI : Subsingleton (F₃ ⊗[B₂] Cl) := eF₃.toEquiv.subsingleton
    haveI : IsDomain H := isDomain_tHens A (maximalIdeal A)
    haveI : Module.Flat A H := tBase_flat A (maximalIdeal A)
    haveI : FaithfulSMul A H := Module.isTorsionFree_iff_faithfulSMul.mp inferInstance
    have hA0H : Algebra.algebraMapSubmonoid H A⁰ ≤ H⁰ := by
      rintro _ ⟨a, ha, rfl⟩
      exact mem_nonZeroDivisors_of_ne_zero fun h ↦ nonZeroDivisors.ne_zero ha
        (FaithfulSMul.algebraMap_injective A H (h.trans (map_zero _).symm))
    haveI : IsDomain BF := IsLocalization.isDomain_of_le_nonZeroDivisors (S := BF) hA0H
    haveI := nontrivial_tensor_integralClosure H B₂ BF E F₃
    exact false_of_nontrivial_of_subsingleton (F₃ ⊗[B₂] Cl)

  have het₃ := WeilConjectures.Etale.isEtaleAt_baseChange_originalOpen A₂ A₃ V₂ V₃ (fun p hp ↦ hp) B₂ Cl
    (Algebra.TensorProduct.includeRight (R := A) (A := H) (B := A₂)).toRingHom
    (fun a ↦ by
      change e₃ (μ ((1 : H) ⊗ₜ a)) = _
      rw [Algebra.TensorProduct.map_tmul, map_one, ← he₃]
      rfl)
    (fun Q _ hQ ↦ hV₂et Q hQ)
  have hμA : ∀ a : A, e₃ (μ (algebraMap H B₂ (algebraMap A H a))) =
      algebraMap A₃ hO₃ (algebraMap A A₃ a) := fun a ↦ by
    rw [← he₃]
    congr 1
    change μ (algebraMap A H a ⊗ₜ 1) = _
    rw [Algebra.TensorProduct.map_tmul, map_one]
    change algebraMap A H a ⊗ₜ[A] (1 : A₃) = (1 : H) ⊗ₜ[A] algebraMap A A₃ a
    rw [Algebra.algebraMap_eq_smul_one (A := H), Algebra.algebraMap_eq_smul_one (A := A₃),
      TensorProduct.smul_tmul]
  have hincl : ∀ b : B₂, Algebra.TensorProduct.includeRight (R := B₂) (A := hO₃) (B := Cl)
      (algebraMap B₂ Cl b) = algebraMap hO₃ C₃ (e₃ (μ b)) := fun b ↦ by
    rw [AlgHom.commutes]
    rfl
  refine ⟨F₃, inferInstance, inferInstance, inferInstance, inferInstance, hfd₃, hsep₃,
    A₃, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hfr₃,
    hfinA₃, hnoethA₃, hnormA₃, hH₃, hsc₃, V₃, hV₃, C₃, inferInstance, inferInstance,
    inferInstance, inferInstance, het₃, inferInstance, h₃tower, hker, r, hr, ⟨eS⟩, e₃, he₃,
    fun T _ κ hκ ↦ ?_⟩
  let κ' : Cl →+* T := κ.comp
    (Algebra.TensorProduct.includeRight (R := B₂) (A := hO₃) (B := Cl)).toRingHom
  obtain ⟨χ, hχ⟩ := WeilConjectures.Etale.exists_ringHom_of_integralClosure H B₂ BF E (A⁰.map (tBase A (maximalIdeal A)))
    T κ' (fun s hs ↦ by
      obtain ⟨a, ha, rfl⟩ := hs
      change IsUnit (κ (Algebra.TensorProduct.includeRight
        (algebraMap B₂ Cl (algebraMap H B₂ (algebraMap A H a)))))
      rw [hincl, hμA]
      exact hκ a (nonZeroDivisors.ne_zero ha))
  refine ⟨χ, fun h ↦ ?_⟩
  rw [hχ]
  change κ (Algebra.TensorProduct.includeRight (algebraMap B₂ Cl (algebraMap H B₂ h))) = _
  rw [hincl]
  congr 3
  change μ (h ⊗ₜ 1) = _
  rw [Algebra.TensorProduct.map_tmul, map_one]
  rfl
end WeilConjectures.Etale
end

end
