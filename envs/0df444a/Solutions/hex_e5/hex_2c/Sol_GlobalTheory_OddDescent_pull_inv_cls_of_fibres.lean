-- Prove2me | solution 1 for GlobalTheory.OddDescent.pull_inv_cls_of_fibres
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:13:51.402846+00:00
-- url     : https://prove2.me/submissions/b73e2ca6-df7b-4f30-ba8e-f0cff2f9dd5e

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_65.hex_20.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsDescentOfIsReduced
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecImageNonzeroLocus
import Definitions.hex_d5.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsRigidifiedTwist
import Definitions.hex_15.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AbelianSchemeIdPowFiniteEtaleSurjective
import Definitions.hex_9f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PullInvClsOfFibres
import Theorems.hex_0c.hex_56.Thm_GlobalTheory_OddDescent_inv_left_comp
import Theorems.hex_10.hex_cc.Thm_GlobalTheory_OddDescent_eSec_inv
import Theorems.hex_7f.hex_2a.Thm_GlobalTheory_CechPic_cls_linComb
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_01.hex_b8.Thm_GlobalTheory_CechPic_pull_id
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory GlobalTheory.OddDescent
open CechPic
namespace GlobalTheory.OddDescent
theorem _root_.solution (hsee : ∀ (R : Type) [CommRing R] [IsReduced R] (A : Over (Sp R)) [GrpObj A] (M N : LB A.left) (Sg : Set (Sp R)), IsAbelianScheme A → M.IsLB → Out.RelAmple A M → N.IsLB → Dense Sg → Out.Rigidified A N → (∀ p ∈ Sg, ∃ (K : Type) (_ : Field K) (x : Sp K ⟶ Sp R) (X : Scheme.{0}) (φ : X ⟶ A.left) (π : X ⟶ Sp K), p ∈ Set.range x ∧ IsPullback φ π A.hom x ∧ ∃ t : (N.pull φ).Gen, t.IsGen) → ∃ t : N.Gen, t.IsGen)
    {R : Type} [CommRing R] [IsReduced R] (A : Over (Sp R)) [GrpObj A] {M N : LB A.left} {Sg : Set (Sp R)}
    (hA : IsAbelianScheme A) (hM : M.IsLB) (hamp : Out.RelAmple A M) (hN : N.IsLB) (hSg : Dense Sg)
    (h : ∀ p ∈ Sg, ∃ (K : Type) (_ : Field K) (x : Sp K ⟶ Sp R) (B : Over (Sp K)) (_ : GrpObj B)
      (φ : B.left ⟶ A.left), p ∈ Set.range x ∧ IsGrpPullback B A x φ ∧
        CechPic.pull (GrpObj.inv : B ⟶ B).left (CechPic.pull φ (cls N hN)) = CechPic.pull φ (cls N hN)) :
    CechPic.pull (GrpObj.inv : A ⟶ A).left (cls N hN) = cls N hN := by
  have hN' := LB.isLB_linComb hN ![(GrpObj.inv : A ⟶ A).left, 𝟙 A.left] ![1, -1]
  have hc : ∀ {Y : Scheme.{0}} (r : Y ⟶ A.left), pull r (cls _ hN') =
      pull (r ≫ (GrpObj.inv : A ⟶ A).left) (cls N hN) - pull r (cls N hN) := by
    intro Y r
    rw [cls_linComb hN, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, neg_smul, pull_id, map_add, map_neg,
      ← pull_comp, sub_eq_add_neg]
  have hR : Out.Rigidified A (LB.LinComb N ![(GrpObj.inv : A ⟶ A).left, 𝟙 A.left] ![1, -1]) := by
    unfold Out.Rigidified
    refine (cls_eq_zero_iff (pull_isLB hN' _)).1 ?_
    rw [cls_pull hN', hc, eSec_inv, sub_self]
  obtain ⟨t, ht⟩ := hsee R A M _ Sg hA hM hamp hN' hSg hR (by
    intro p hp
    obtain ⟨K, hK, x, B, hB, φ, hpx, hφ, he⟩ := h p hp
    refine ⟨K, hK, x, B.left, φ, B.hom, hpx, hφ.1, ?_⟩
    refine (cls_eq_zero_iff (pull_isLB hN' φ)).1 ?_
    rw [cls_pull hN', hc, ← inv_left_comp hφ, pull_comp, he, sub_self])
  have h0 := (cls_eq_zero_iff hN').2 ⟨t, ht⟩
  rw [cls_linComb hN, Fin.sum_univ_two] at h0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, neg_smul, pull_id] at h0
  exact add_neg_eq_zero.1 h0
end GlobalTheory.OddDescent
