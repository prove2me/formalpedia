-- Prove2me | solution 1 for GlobalTheory.ConstTheta.lam_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:46:19.607096+00:00
-- url     : https://prove2.me/submissions/b26f1b08-bb03-4c46-9ed9-3fb1d950df2b

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_0a.hex_05.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SubsingletonSpDualNumber
import Definitions.hex_4f.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveRestrictPointsOfEtaleOfHenselian
import Definitions.hex_11.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FormallyUnramifiedMulInvertibleInteger
import Definitions.hex_91.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsAffineOpenInfOfIsSeparated
import Definitions.hex_88.hex_11.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfSmallExtension
import Definitions.hex_c5.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelAbelianSchemeConstOverDualNumbers
import Theorems.hex_34.hex_9a.Thm_GlobalTheory_ConstTheta_fst_eq_zero_of_mem
import Theorems.hex_30.hex_e9.Thm_GlobalTheory_CechPic_cls_cube_two
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_24.hex_ed.Thm_GlobalTheory_CechPic_lam_one_left
import Theorems.hex_7c.hex_8f.Thm_GlobalTheory_CechPic_lam_one_right
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_4c.hex_95.Thm_GlobalTheory_CechPic_pull_lam
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_4c.hex_92.Thm_GlobalTheory_KuennethOne_kuenneth_injective
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_d7.hex_2e.Thm_GlobalTheory_SmallExtLift_exists_gen_of_small_extension
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory GlobalTheory.ConstTheta
open GlobalTheory.CechPic
variable {K : Type} [Field K]
variable {A : Over (Sp (DualNumber K))} {A₀ : Over (Sp K)} [GrpObj A] [GrpObj A₀] {io : A₀.left ⟶ A.left}
  {ψ : A.left ⟶ A₀.left}
namespace GlobalTheory.ConstTheta
theorem _root_.solution (hG : Out.GlobalFnsSt) (hA : IsAbelianScheme A)
    (hi : IsPullback io A₀.hom A.hom (spMap (TrivSqZeroExt.fstHom K K K).toRingHom))
    (q : Pic A.left) (hq : pull io q = 0) {T : Over (Sp (DualNumber K))} (x y : T ⟶ A) : lam q x y = 0 := by
  letI := hA.comm
  obtain ⟨Q, hQ, rfl⟩ := cls_surj q
  have hN : (cubeLB A ![fst A A, snd A A] Q).IsLB := LB.isLB_linComb hQ _ _
  have eN := cls_cube_two hQ _ _ hN
  have ax : ∀ {T : Over (Sp (DualNumber K))} (u v : T ⟶ A), lam (cls Q hQ) u v = 0 →
      ∃ t : LB.Gen ((cubeLB A ![fst A A, snd A A] Q).pull (lift u v).left), t.IsGen := fun u v h => by
    rw [← cls_eq_zero_iff (pull_isLB hN _), cls_pull hN, eN, pull_lam, lift_fst, lift_snd, h]
  let mk := Ideal.Quotient.mk (Ideal.span {(DualNumber.eps : DualNumber K)})
  let π : Over.mk (pullback.snd (A ⊗ A).hom (spMap mk) ≫ spMap mk) ⟶ A ⊗ A :=
    Over.homMk (pullback.fst _ _) pullback.condition
  have fac : spMap mk = spMap (mk.comp (algebraMap K (DualNumber K))) ≫
      spMap (TrivSqZeroExt.fstHom K K K).toRingHom := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    refine RingHom.ext fun a => Ideal.Quotient.eq.2 (Ideal.mem_span_singleton'.2 ⟨algebraMap K _ a.snd, ?_⟩)
    ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]
  have van : ∀ z : Over.mk (pullback.snd (A ⊗ A).hom (spMap mk) ≫ spMap mk) ⟶ A, pull z.left (cls Q hQ) = 0 := by
    intro z
    have w : z.left ≫ A.hom = (pullback.snd (A ⊗ A).hom (spMap mk) ≫
        spMap (mk.comp (algebraMap K (DualNumber K)))) ≫ spMap (TrivSqZeroExt.fstHom K K K).toRingHom := by
      rw [Over.w, Category.assoc, ← fac]; rfl
    rw [← hi.lift_fst z.left _ w, pull_comp, hq, map_zero]
  have hε : (DualNumber.eps : DualNumber K) ∈ IsLocalRing.maximalIdeal (DualNumber K) := fun hu => by
    simpa using TrivSqZeroExt.isUnit_iff_isUnit_fst.1 hu
  have H := SmallExtLift.exists_gen_of_small_extension hG KuennethOne.kuenneth_injective (DualNumber K)
    DualNumber.eps (fun a ha => by
      have := fst_eq_zero_of_mem ha
      ext <;> simp [this]) A hA _ hN (ax _ _ (lam_one_right _ _)) (ax _ _ (lam_one_left _ _)) _
    (pullback.fst _ _) (pullback.snd _ _) (IsPullback.of_hasPullback _ _) hε (by
      have := ax (π ≫ fst A A) (π ≫ snd A A) (by simp only [lam, van]; simp)
      rw [← comp_lift, lift_fst_snd, Category.comp_id] at this
      exact this)
  have H' := congrArg (pull (lift x y).left) (eN.symm.trans ((cls_eq_zero_iff hN).2 H))
  rwa [pull_lam, lift_fst, lift_snd, map_zero] at H'
end GlobalTheory.ConstTheta
