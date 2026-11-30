-- Prove2me | solution 1 for PositivityTheory.Xgn.TestGroupPoint.exists_der_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:30:59.861599+00:00
-- url     : https://prove2.me/submissions/df803157-0edb-4f35-9c7f-9b87c8fe2d38

import Mathlib
import Definitions.hex_af.hex_cd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsDerAt0
import Definitions.hex_81.hex_ef.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExtTensor
import Definitions.hex_25.hex_07.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatBcTors
import Definitions.hex_e0.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueTangentDualNumberStatement
import Definitions.hex_1b.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsDenominatorRegular
import Definitions.hex_6a.hex_20.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ValAtSpecMap
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_a9.hex_03.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_apply
import Theorems.hex_cb.hex_bd.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_id
import Theorems.hex_01.hex_30.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_pointsFunctor_obj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_apply
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_id
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.pointsFunctor_obj



set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.Num.FamEx
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestGroupPoint
variable {R RC C N W : Type} [CommRing R] [IsDomain R] [CommRing RC] [IsDomain RC] [Field C] [Algebra R RC]
  [Algebra RC C] [AddCommGroup N] [Finite N] [AddCommGroup W] [Module RC W] [Module R W] [IsScalarTower R RC W]
namespace PositivityTheory.Xgn.TestGroupPoint
theorem _root_.solution (h1 : Function.Injective (algebraMap R RC)) (h2 : Function.Injective (algebraMap RC C))
    (φ : R →+* C) (hφ : ∀ r, algebraMap RC C (algebraMap R RC r) = φ r)
    {A : Subalgebra R (Multiplicative N → R)} (hA : IsHopfOrder A) (d : A →ₗ[R] W)
    (hd : ∀ a b : A, d (a * b) = a.1 1 • d b + b.1 1 • d a) (M : Submodule RC (N → C))
    (hM : M = Submodule.span RC {f | ∃ g ∈ A, f = fun x => φ (g (Multiplicative.ofAdd x))}) :
    ∃ Dv : M →ₗ[RC] W, IsDerAt0 M Dv ∧
      ∀ (a : A) (f : M), (∀ x, f.1 x = φ (a.1 (Multiplicative.ofAdd x))) → Dv f = d a := by
  classical
  haveI : Fintype N := Fintype.ofFinite N
  obtain ⟨d₀, hd₀, hfull⟩ := hA.full
  haveI : Module.Projective R A := hA.projective
  let lam : A →ₗ[R] (N → RC) :=
    { toFun := fun a x => algebraMap R RC (a.1 (Multiplicative.ofAdd x))
      map_add' := fun a b => by
        funext x
        simp
      map_smul' := fun r a => by
        funext x
        simp [Algebra.smul_def] }
  let Λ : RC ⊗[R] A →ₗ[RC] (N → RC) := LinearMap.liftBaseChange RC lam
  let D : RC ⊗[R] A →ₗ[RC] W := LinearMap.liftBaseChange RC d
  let Φ : RC ⊗[R] A →ₗ[RC] (N → C) :=
    (LinearMap.pi fun x => (Algebra.linearMap RC C) ∘ₗ LinearMap.proj x) ∘ₗ Λ
  have hΦ : ∀ t x, Φ t x = algebraMap RC C (Λ t x) := fun t x => rfl
  have hΛ : ∀ (c : RC) (a : A) (x : N),
      Λ (c ⊗ₜ a) x = c * algebraMap R RC (a.1 (Multiplicative.ofAdd x)) := by
    intro c a x
    simp [Λ, lam, LinearMap.liftBaseChange_tmul]
  have hΛmul : ∀ t t' : RC ⊗[R] A, Λ (t * t') = Λ t * Λ t' := by
    intro t t'
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul c a =>
      induction t' using TensorProduct.induction_on with
      | zero => simp
      | tmul c' a' =>
        funext x
        rw [Algebra.TensorProduct.tmul_mul_tmul, Pi.mul_apply, hΛ, hΛ, hΛ]
        simp only [Subalgebra.coe_mul, Pi.mul_apply, map_mul]
        ring
      | add u v hu hv => rw [mul_add, map_add, hu, hv, map_add, mul_add]
    | add u v hu hv => rw [add_mul, map_add, hu, hv, map_add, add_mul]
  have hDmul : ∀ t t' : RC ⊗[R] A, D (t * t') = Λ t 0 • D t' + Λ t' 0 • D t := by
    intro t t'
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul c a =>
      induction t' using TensorProduct.induction_on with
      | zero => simp
      | tmul c' a' =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, hΛ, hΛ]
        simp only [D, LinearMap.liftBaseChange_tmul, ofAdd_zero]
        rw [hd, smul_add, ← algebraMap_smul RC (a.1 1) (d a'), ← algebraMap_smul RC (a'.1 1) (d a)]
        module
      | add u v hu hv =>
        rw [mul_add, map_add, hu, hv, map_add, map_add, Pi.add_apply, add_smul, smul_add]
        abel
    | add u v hu hv =>
      rw [add_mul, map_add, hu, hv, map_add, map_add, Pi.add_apply, add_smul, smul_add]
      abel
  have hinjΛ : Function.Injective Λ := by
    let e : N → A := fun x =>
      ⟨d₀ • (fun y => if Multiplicative.toAdd y = x then (1 : R) else 0), hfull _⟩
    let Ψ : (N → RC) →ₗ[RC] RC ⊗[R] A :=
      { toFun := fun g => ∑ x : N, g x ⊗ₜ e x
        map_add' := by
          intro g g'
          simp [TensorProduct.add_tmul, Finset.sum_add_distrib]
        map_smul' := by
          intro c g
          simp [Finset.smul_sum, TensorProduct.smul_tmul', smul_eq_mul] }
    have hsum : ∀ a : A, ∑ x : N, a.1 (Multiplicative.ofAdd x) • e x = d₀ • a := by
      intro a
      apply Subtype.ext
      funext y
      simp [e, Finset.sum_apply, mul_ite, Finset.sum_ite_eq]
      ring
    have key : ∀ t, Ψ (Λ t) = algebraMap R RC d₀ • t := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul c a =>
        calc Ψ (Λ (c ⊗ₜ a)) = ∑ x : N, (c * algebraMap R RC (a.1 (Multiplicative.ofAdd x))) ⊗ₜ e x := by
              simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, hΛ]
          _ = ∑ x : N, c ⊗ₜ (a.1 (Multiplicative.ofAdd x) • e x) := by
              congr 1
              funext x
              rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_comm]
          _ = c ⊗ₜ (d₀ • a) := by rw [← TensorProduct.tmul_sum, hsum]
          _ = algebraMap R RC d₀ • (c ⊗ₜ a) := by rw [TensorProduct.tmul_smul, algebraMap_smul]
      | add u v hu hv => rw [map_add, map_add, hu, hv, smul_add]
    intro t t' htt'
    have h0 : algebraMap R RC d₀ • (t - t') = 0 := by
      rw [smul_sub, ← key, ← key, htt', sub_self]
    have hne : algebraMap R RC d₀ ≠ 0 := fun h' => hd₀ (h1 (h'.trans (map_zero _).symm))
    exact sub_eq_zero.1 ((Module.IsTorsionFree.isSMulRegular (isRegular_of_ne_zero hne))
      (h0.trans (smul_zero _).symm))
  have hinj : Function.Injective Φ := by
    intro t t' h
    apply hinjΛ
    funext x
    exact h2 (congrFun h x)
  have hΦ1 : ∀ a : A, Φ (1 ⊗ₜ a) = fun x => φ (a.1 (Multiplicative.ofAdd x)) := by
    intro a
    funext x
    rw [hΦ, hΛ, _root_.one_mul, hφ]
  have hMle : M ≤ LinearMap.range Φ := by
    rw [hM, Submodule.span_le]
    rintro f ⟨g, hg, rfl⟩
    exact ⟨1 ⊗ₜ ⟨g, hg⟩, hΦ1 _⟩
  have hE : ∀ f : M, Φ ((LinearEquiv.ofInjective Φ hinj).symm (Submodule.inclusion hMle f)) = f.1 := by
    intro f
    exact congrArg Subtype.val ((LinearEquiv.ofInjective Φ hinj).apply_symm_apply (Submodule.inclusion hMle f))
  have hpre : ∀ (f : M) (t : RC ⊗[R] A), Φ t = f.1 →
      (LinearEquiv.ofInjective Φ hinj).symm (Submodule.inclusion hMle f) = t := by
    intro f t ht
    apply hinj
    rw [hE, ht]
  refine ⟨D ∘ₗ (LinearEquiv.ofInjective Φ hinj).symm.toLinearMap ∘ₗ Submodule.inclusion hMle, ?_, ?_⟩
  · intro f g h a b hfg ha hb
    have haf : Λ ((LinearEquiv.ofInjective Φ hinj).symm (Submodule.inclusion hMle f)) 0 = a :=
      h2 ((congrFun (hE f) 0).trans ha.symm)
    have hbg : Λ ((LinearEquiv.ofInjective Φ hinj).symm (Submodule.inclusion hMle g)) 0 = b :=
      h2 ((congrFun (hE g) 0).trans hb.symm)
    show D ((LinearEquiv.ofInjective Φ hinj).symm (Submodule.inclusion hMle h)) =
      a • D ((LinearEquiv.ofInjective Φ hinj).symm (Submodule.inclusion hMle g)) +
        b • D ((LinearEquiv.ofInjective Φ hinj).symm (Submodule.inclusion hMle f))
    rw [hpre h (((LinearEquiv.ofInjective Φ hinj).symm (Submodule.inclusion hMle f)) *
      ((LinearEquiv.ofInjective Φ hinj).symm (Submodule.inclusion hMle g))) ?_, hDmul, haf, hbg]
    funext x
    rw [hΦ, hΛmul, Pi.mul_apply, map_mul, ← hΦ, ← hΦ, hE, hE, hfg, Pi.mul_apply]
  · intro a f hf
    show D ((LinearEquiv.ofInjective Φ hinj).symm (Submodule.inclusion hMle f)) = d a
    rw [hpre f (1 ⊗ₜ a) (by
      rw [hΦ1]
      funext x
      exact (hf x).symm)]
    simp [D, LinearMap.liftBaseChange_tmul]
end PositivityTheory.Xgn.TestGroupPoint
