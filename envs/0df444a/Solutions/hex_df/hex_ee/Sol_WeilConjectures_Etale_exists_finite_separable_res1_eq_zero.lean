-- Prove2me | solution 1 for WeilConjectures.Etale.exists_finite_separable_res1_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:49:44.640153+00:00
-- url     : https://prove2.me/submissions/b15a3a11-9fd7-45ad-ba4e-65f62cf22aa1

import Mathlib
import Theorems.hex_ef.hex_81.Thm_Polynomial_henselianOrigin_isDomain_and_isIntegrallyClosed
import Theorems.hex_95.hex_0c.Thm_WeilConjectures_Etale_HenselNoeth_isNoetherianRing_pairHenselization
import Theorems.hex_65.hex_60.Thm_WeilConjectures_PoincareDuality_AcycLocal_isDomain_tHens
import Theorems.hex_39.hex_01.Thm_WeilConjectures_PoincareDuality_AcycLocal_tBase_flat
import Theorems.hex_c0.hex_21.Thm_WeilConjectures_P1Proper_TorsorClass_torsorClassHyp
import Theorems.hex_d4.hex_89.Thm_WeilConjectures_Etale_exists_algHom_genericFiber_of_split
import Theorems.hex_fc.hex_2b.Thm_WeilConjectures_Etale_exists_extension_split_generic_map
import Theorems.hex_ab.hex_13.Thm_WeilConjectures_Etale_exists_pairHenselization_origin_algEquiv
import Theorems.hex_96.hex_4d.Thm_WeilConjectures_Etale_torsor_components_isGalois

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_finite_separable_res1_eq_zero`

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

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing Polynomial
open scoped TensorProduct nonZeroDivisors
open WeilConjectures.PoincareDuality.AcycLocal WeilConjectures.P1Proper.Torsor0A5G WeilConjectures.Etale.PuncturedSectionAlgebra

namespace WeilConjectures.Etale

/-- A class in $H^1$ of the generic fibre dies after a finite separable extension -/
theorem _root_.solution
    (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    [HenselianLocalRing A] [IsSepClosed (ResidueField A)]
    (F : Type) [Field F] [Algebra A F] [IsFractionRing A F]
    (BF : Type) [CommRing BF] [Algebra (THens A (maximalIdeal A)) BF]
    [IsLocalization (A⁰.map (tBase A (maximalIdeal A))) BF]
    (M : Ab.{1}) [Finite M] (hM : IsUnit ((Nat.card M : ℕ) : A))
    (ξ : H1 (Spec (.of BF)) M) :
    ∃ (F' : Type) (_ : Field F') (_ : Algebra F F') (_ : Algebra A F')
      (_ : IsScalarTower A F F'), FiniteDimensional F F' ∧ Algebra.IsSeparable F F' ∧
      ∀ (BF' : Type) [CommRing BF'] (ζ : BF →+* BF') (ζ' : F' →+* BF'),
        (∀ a : A, ζ (algebraMap (THens A (maximalIdeal A)) BF (tBase A (maximalIdeal A) a)) =
          ζ' (algebraMap A F' a)) →
        res1 (Spec.map (CommRingCat.ofHom ζ)) M ξ = 0 := by
  classical
  letI : Algebra A (THens A (maximalIdeal A)) := (tBase A (maximalIdeal A)).toAlgebra
  set H := THens A (maximalIdeal A)

  haveI : IsDomain H := isDomain_tHens A (maximalIdeal A)
  haveI : Module.Flat A H := tBase_flat A (maximalIdeal A)
  haveI : FaithfulSMul A H := Module.isTorsionFree_iff_faithfulSMul.mp inferInstance
  haveI : IsNoetherianRing H :=
    WeilConjectures.Etale.HenselNoeth.isNoetherianRing_pairHenselization _
  obtain ⟨eo⟩ := exists_pairHenselization_origin_algEquiv A
  obtain ⟨_, hico⟩ := Polynomial.henselianOrigin_isDomain_and_isIntegrallyClosed A
  haveI : IsIntegrallyClosed H := hico.of_equiv eo.toRingEquiv.symm
  haveI hloc : IsLocalization (Algebra.algebraMapSubmonoid H A⁰) BF := ‹_›
  have hA0H : Algebra.algebraMapSubmonoid H A⁰ ≤ H⁰ := by
    rintro _ ⟨a, ha, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero fun h ↦ nonZeroDivisors.ne_zero ha
      (FaithfulSMul.algebraMap_injective A H (h.trans (map_zero _).symm))
  haveI : IsDomain BF := IsLocalization.isDomain_of_le_nonZeroDivisors (S := BF) hA0H
  haveI : IsNoetherianRing BF :=
    IsLocalization.isNoetherianRing (Algebra.algebraMapSubmonoid H A⁰) BF inferInstance
  haveI : IsIntegrallyClosed BF :=
    isIntegrallyClosed_of_isLocalization BF (Algebra.algebraMapSubmonoid H A⁰) hA0H

  obtain ⟨cl, hcl⟩ := WeilConjectures.P1Proper.TorsorClass.torsorClassHyp M
  obtain ⟨P, rfl⟩ := hcl.surj _ ξ

  letI : Algebra BF Γ(P.E, ⊤) := (sectionRingMap P.p).toAlgebra
  obtain ⟨-, -, -, -, -, hcomp⟩ := torsor_components_isGalois BF P
  haveI : IsAffine P.E := isAffine_of_isAffineHom P.p
  haveI : Nonempty P.E := by
    haveI : Nontrivial BF := inferInstance
    obtain ⟨x⟩ : Nonempty (Spec (.of BF)) := PrimeSpectrum.nonempty_iff_nontrivial.mpr inferInstance
    obtain ⟨y, -⟩ := P.surj x
    exact ⟨y⟩
  haveI : Nontrivial Γ(P.E, ⊤) := by
    obtain ⟨y⟩ := (inferInstance : Nonempty P.E)
    exact PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨P.E.isoSpec.hom y⟩
  obtain ⟨m₀, hm₀⟩ := Ideal.exists_maximal Γ(P.E, ⊤)
  obtain ⟨q, hq, -⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal Γ(P.E, ⊤))) bot_le
    (J := m₀)
  haveI hqp : q.IsPrime := Ideal.minimalPrimes_isPrime hq
  obtain ⟨hEet, hEfin, hgalq⟩ := hcomp q hq
  set E := Γ(P.E, ⊤) ⧸ q
  letI : Algebra H E := ((algebraMap BF E).comp (algebraMap H BF)).toAlgebra
  haveI : IsScalarTower H BF E := IsScalarTower.of_algebraMap_eq' rfl
  haveI : FaithfulSMul BF E := Module.isTorsionFree_iff_faithfulSMul.mp inferInstance
  let K := FractionRing BF
  let L := FractionRing E
  haveI : FaithfulSMul BF L := (faithfulSMul_iff_algebraMap_injective BF L).mpr (by
    rw [IsScalarTower.algebraMap_eq BF E L]
    exact (IsFractionRing.injective E L).comp (FaithfulSMul.algebraMap_injective BF E))
  letI : Algebra K L := FractionRing.liftAlgebra BF L
  obtain ⟨hgal, hfd, hdvd⟩ := hgalq K L
  have hm : IsUnit ((Module.finrank K L : ℕ) : A) :=
    isUnit_of_dvd_unit (Nat.cast_dvd_cast hdvd) hM

  obtain ⟨F₃, _, _, _, _, hfd₃, hsep₃, A₃, _, _, _, _, _, _, -, hnoeth₃, hnorm₃, hH₃, hsc₃, V₃,
    hV₃, C₃, _, _, hCfin, hCfp, het₃, _, _, hker, r, hr, hsplit, e₃, he₃, hlift⟩ :=
    exists_extension_split_generic_map A F BF E K L hm
  haveI := hnoeth₃
  haveI := hnorm₃
  haveI := hsc₃
  haveI := hCfin
  haveI := hCfp
  obtain ⟨σ⟩ := exists_algHom_genericFiber_of_split A₃ V₃ hV₃ C₃ het₃ F₃ hker r hr hsplit
  set hO₃ := henselianOrigin A₃

  set T := H ⊗[A] F₃
  have hinjA : Function.Injective (algebraMap A F₃) := by
    rw [IsScalarTower.algebraMap_eq A F F₃]
    exact (algebraMap F F₃).injective.comp (IsFractionRing.injective A F)
  let ρ : H ⊗[A] A₃ →ₐ[A] T := Algebra.TensorProduct.map (AlgHom.id A H)
    (IsScalarTower.toAlgHom A A₃ F₃)
  letI : Algebra A₃ T := ((Algebra.TensorProduct.includeRight (R := A) (A := H) (B := F₃)).toRingHom.comp
    (algebraMap A₃ F₃)).toAlgebra
  have hρ₁ : ∀ a : A₃, ρ (e₃.symm (algebraMap A₃ hO₃ a)) = algebraMap A₃ T a := fun a ↦ by
    rw [← he₃, e₃.symm_apply_apply, Algebra.TensorProduct.map_tmul, map_one]
    rfl
  let τ₁ : hO₃ →ₐ[A₃] T :=
    { ρ.toRingHom.comp e₃.symm.toRingHom with commutes' := hρ₁ }
  let τ₂ : F₃ →ₐ[A₃] T :=
    { (Algebra.TensorProduct.includeRight (R := A) (A := H) (B := F₃)).toRingHom with
      commutes' := fun _ ↦ rfl }
  let τ : hO₃ ⊗[A₃] F₃ →ₐ[A₃] T := Algebra.TensorProduct.lift τ₁ τ₂ fun _ _ ↦ Commute.all _ _
  let κ : C₃ →+* T := τ.toRingHom.comp σ.toRingHom
  have hκz : ∀ z : hO₃, κ (algebraMap hO₃ C₃ z) = τ₁ z := fun z ↦ by
    change τ (σ (algebraMap hO₃ C₃ z)) = _
    rw [σ.commutes, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply,
      Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  obtain ⟨χ, hχ⟩ := hlift T κ fun a ha ↦ by
    rw [hκz]
    change IsUnit (ρ (e₃.symm (algebraMap A₃ hO₃ (algebraMap A A₃ a))))
    rw [hρ₁]
    change IsUnit (Algebra.TensorProduct.includeRight (algebraMap A₃ F₃ (algebraMap A A₃ a)))
    refine IsUnit.map _ ?_
    rw [← IsScalarTower.algebraMap_apply]
    exact ((map_ne_zero_iff _ hinjA).mpr ha).isUnit
  have hχH : ∀ h : H, χ (algebraMap H E h) = h ⊗ₜ 1 := fun h ↦ by
    rw [hχ, hκz]
    change ρ (e₃.symm (e₃ (h ⊗ₜ 1))) = _
    rw [e₃.symm_apply_apply, Algebra.TensorProduct.map_tmul, map_one]
    rfl
  refine ⟨F₃, inferInstance, inferInstance, inferInstance, inferInstance, hfd₃, hsep₃,
    fun BF' _ ζ ζ' hζ ↦ ?_⟩

  letI : Algebra A BF' := (ζ'.comp (algebraMap A F₃)).toAlgebra
  let lH : H →ₐ[A] BF' :=
    { ζ.comp (algebraMap H BF) with commutes' := fun a ↦ hζ a }
  let lF : F₃ →ₐ[A] BF' := { ζ' with commutes' := fun _ ↦ rfl }
  let lam : T →ₐ[A] BF' := Algebra.TensorProduct.lift lH lF fun _ _ ↦ Commute.all _ _

  let ω : Γ(P.E, ⊤) →+* BF' := lam.toRingHom.comp (χ.comp (Ideal.Quotient.mk q))
  have hω : ω.comp (sectionRingMap P.p) = ζ := by
    refine IsLocalization.ringHom_ext (Algebra.algebraMapSubmonoid H A⁰) (RingHom.ext fun h ↦ ?_)
    change lam (χ (algebraMap H E h)) = ζ (algebraMap H BF h)
    rw [hχH, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    rfl

  let s : Spec (.of BF') ⟶ P.E := Spec.map (CommRingCat.ofHom ω) ≫ P.E.isoSpec.inv
  have hs : s ≫ P.p = Spec.map (CommRingCat.ofHom ζ) := by
    change Spec.map (CommRingCat.ofHom ω) ≫ P.E.isoSpec.inv ≫ P.p = _
    rw [← Scheme.isoSpec_inv_naturality, Scheme.isoSpec_Spec_inv, ← Spec.map_comp, ← Spec.map_comp,
      ← hω]
    rfl

  set g := Spec.map (CommRingCat.ofHom ζ)
  have h1 : cl _ (P.pullback g) = res1 g M (cl _ P) :=
    hcl.pullback _ _ g P (P.pullback g) (pullback.fst P.p g) (P.isPullback_pullback g)
      (fun m ↦ P.act_pullback_fst g m)
  have h2 : cl _ (P.pullback g) = 0 := (hcl.eq_zero_iff _ _).mpr
    ⟨pullback.lift s (𝟙 _) (by rw [hs, Category.id_comp]), pullback.lift_snd _ _ _⟩
  rw [← h1, h2]

end WeilConjectures.Etale
end

end
