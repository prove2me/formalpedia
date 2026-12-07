-- Prove2me | solution 1 for WeilConjectures.Etale.finite_etale_integralClosure_of_etale_over_kummer
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:59:08.369249+00:00
-- url     : https://prove2.me/submissions/6592d85c-809e-492d-a275-62f7b5ef6f80

import Mathlib
import Theorems.hex_d0.hex_f8.Thm_WeilConjectures_Etale_exists_eq_of_isIntegral_away_of_normal
import Theorems.hex_77.hex_f5.Thm_WeilConjectures_Etale_finite_etale_integralClosure_tensor_adjoinRoot
import Theorems.hex_04.hex_bb.Thm_WeilConjectures_Etale_tHensLocalization_abhyankar_hypotheses
import Theorems.hex_12.hex_07.Thm_WeilConjectures_Etale_tHensLocalization_ne_zero
import Theorems.hex_29.hex_26.Thm_Algebra_Etale_isDomain_and_isIntegrallyClosed_of_isLocalization_atPrime

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.finite_etale_integralClosure_of_etale_over_kummer`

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

open Polynomial IsLocalRing TensorProduct
open WeilConjectures.PoincareDuality.AcycLocal

namespace WeilConjectures.Etale

/-- Abhyankar's lemma after an étale base change of the root extension -/
theorem _root_.solution
    (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    [HenselianLocalRing A] (p : Ideal A) [p.IsPrime] (π : A) (hπ0 : π ≠ 0) (hπp : π ∈ p)
    (hπ : ∀ a ∈ p, ∃ s, s ∉ p ∧ s * a ∈ Ideal.span {π}) (n : ℕ) (hn : IsUnit (n : A))
    (R : Type) [CommRing R] [Algebra (THens A (maximalIdeal A)) R]
    [IsLocalization (p.primeCompl.map (tBase A (maximalIdeal A))) R]
    (ϖ : R) (hϖ : ϖ = algebraMap (THens A (maximalIdeal A)) R (tBase A (maximalIdeal A) π))
    (f : R[X]) (hf : f = X ^ n - C ϖ)
    (Rπ E K L G : Type) [CommRing Rπ] [Algebra R Rπ] [IsLocalization.Away ϖ Rπ]
    [CommRing E] [IsDomain E] [Algebra R E] [Algebra Rπ E] [IsScalarTower R Rπ E]
    [Module.Finite Rπ E] [Algebra.Etale Rπ E]
    [Field K] [Field L] [Algebra R K] [IsFractionRing R K] [Algebra E L] [IsFractionRing E L]
    [Algebra K L] [Algebra R L] [IsScalarTower R K L] [IsScalarTower R E L]
    [Group G] [Finite G] [MulSemiringAction G L] [IsGaloisGroup G K L] (hG : Nat.card G = n)
    (T : Type) [CommRing T] [Algebra (AdjoinRoot f) T] [Algebra.Etale (AdjoinRoot f) T]
    [Algebra R T] [IsScalarTower R (AdjoinRoot f) T]
    (Y : Type) [CommRing Y] [Algebra T Y] [Algebra R Y] [Algebra E Y] [IsScalarTower R T Y]
    [IsScalarTower R E Y] [Algebra.IsPushout R T E Y] :
    Module.Finite T (integralClosure T Y) ∧ Algebra.Etale T (integralClosure T Y) := by
  classical
  subst hf
  obtain ⟨hdomR, hnoeth, hnR, hdom1, hic1, hreg, hdvr⟩ :=
    tHensLocalization_abhyankar_hypotheses A p π hπ0 hπp hπ n hn R ϖ hϖ _ rfl
  haveI := hdomR
  haveI := hdom1
  haveI := hic1
  obtain ⟨hC'fin, hC'et, hC'loc⟩ := finite_etale_integralClosure_tensor_adjoinRoot
    (R := R) (Rπ := Rπ) (E := E) (K := K) (L := L) (G := G) ϖ n hnR _ rfl hreg hdvr hG
  set R₁ := AdjoinRoot (X ^ n - C ϖ)
  set Y₁ := R₁ ⊗[R] E
  set C' := integralClosure R₁ Y₁
  haveI := hC'fin
  haveI := hC'et
  haveI := hC'loc
  set x : R₁ := AdjoinRoot.root (X ^ n - C ϖ)

  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hn
  have hfdeg : (X ^ n - C ϖ : R[X]).natDegree = n := natDegree_X_pow_sub_C
  have hx : x ∈ nonZeroDivisors R₁ := by
    refine mem_nonZeroDivisors_of_ne_zero fun hx0 ↦ ?_
    have hϖ0 : ϖ ≠ 0 := hϖ ▸ tHensLocalization_ne_zero A p π hπ0 R
    have hroot : x ^ n = AdjoinRoot.of (X ^ n - C ϖ) ϖ := by
      have := AdjoinRoot.eval₂_root (X ^ n - C ϖ)
      rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at this
      exact this
    rw [hx0, zero_pow hn0] at hroot
    refine hϖ0 (AdjoinRoot.of.injective_of_degree_ne_zero ?_ (hroot.symm.trans (map_zero _).symm))
    rw [degree_eq_natDegree (fun h ↦ by simp [h] at hfdeg; exact hn0 hfdeg.symm), hfdeg]
    exact_mod_cast hn0

  let T' := T ⊗[R₁] C'
  haveI : Algebra.Etale T T' := inferInstance
  haveI : Module.Finite T T' := inferInstance
  haveI : Algebra.Etale R₁ T' := Algebra.Etale.comp R₁ T T'

  let Ty := T ⊗[R₁] Y₁
  let φ : T' →ₐ[T] Ty := Algebra.TensorProduct.map (AlgHom.id T T) (IsScalarTower.toAlgHom R₁ C' Y₁)
  letI : Algebra T' Ty := φ.toRingHom.toAlgebra
  haveI : IsScalarTower T T' Ty := IsScalarTower.of_algebraMap_eq fun t ↦ (φ.commutes t).symm
  have hloc : IsLocalization ((Submonoid.powers (algebraMap R₁ C' x)).map
      (Algebra.TensorProduct.includeRight (R := R₁) (A := T))) Ty :=
    IsLocalization.tensorProduct_tensorProduct_right R₁ T _ Y₁ (by
      ext c
      rfl)
  set y : T' := algebraMap R₁ T' x with hy
  have hyc : (Algebra.TensorProduct.includeRight (R := R₁) (A := T)) (algebraMap R₁ C' x) = y := by
    change (1 : T) ⊗ₜ[R₁] algebraMap R₁ C' x = algebraMap R₁ T' x
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one (A := C'),
      Algebra.algebraMap_eq_smul_one (A := T), TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  have hlocy : IsLocalization.Away y Ty := by
    rw [Submonoid.map_powers, hyc] at hloc
    exact hloc
  haveI := hlocy

  have hyreg : y ∈ nonZeroDivisors T' := by
    have hreg' : IsSMulRegular T' x := (Module.IsTorsionFree.isSMulRegular (R := R₁) (M := T'))
      (isRegular_iff_mem_nonZeroDivisors.mpr hx)
    rw [mem_nonZeroDivisors_iff]
    refine ⟨fun z hz ↦ hreg' ?_, fun z hz ↦ hreg' ?_⟩
    · show x • z = x • (0 : T')
      rw [smul_zero]
      exact (Algebra.smul_def x z).trans (by rw [← hy]; exact hz)
    · show x • z = x • (0 : T')
      rw [smul_zero]
      exact (Algebra.smul_def x z).trans (by rw [← hy, mul_comm]; exact hz)

  have hnorm : ∀ (P : Ideal T') [P.IsMaximal],
      IsDomain (Localization.AtPrime P) ∧ IsIntegrallyClosed (Localization.AtPrime P) :=
    fun P _ ↦ Algebra.Etale.isDomain_and_isIntegrallyClosed_of_isLocalization_atPrime R₁ T' P
      (Localization.AtPrime P)

  have hinj : Function.Injective φ :=
    IsLocalization.injective (M := Submonoid.powers y) Ty
      ((Submonoid.powers_le).mpr hyreg)
  have hrange : φ.range = integralClosure T Ty := by
    refine le_antisymm ?_ fun t ht ↦ ?_
    · rintro _ ⟨s, rfl⟩
      exact (Algebra.IsIntegral.isIntegral (R := T) s).map φ
    · obtain ⟨s, hs⟩ := exists_eq_of_isIntegral_away_of_normal y hyreg hnorm t ht.tower_top
      exact ⟨s, hs⟩
  let e₀ : T' ≃ₐ[T] integralClosure T Ty :=
    (AlgEquiv.ofInjective φ hinj).trans (Subalgebra.equivOfEq _ _ hrange)

  let eY : Ty ≃ₐ[T] Y :=
    (Algebra.TensorProduct.cancelBaseChange R R₁ T T E).trans (Algebra.IsPushout.equiv R T E Y)
  have hmap : (integralClosure T Ty).map eY.toAlgHom = integralClosure T Y :=
    integralClosure_map_algEquiv (R := T) eY
  let e : T' ≃ₐ[T] integralClosure T Y :=
    e₀.trans ((AlgEquiv.subalgebraMap eY (integralClosure T Ty)).trans
      (Subalgebra.equivOfEq _ _ hmap))
  exact ⟨Module.Finite.equiv e.toLinearEquiv, Algebra.Etale.of_equiv e⟩

end WeilConjectures.Etale
end

end
