-- Prove2me | solution 1 for GlobalTheory.TripleGlue.local_identities
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:54:47.186006+00:00
-- url     : https://prove2.me/submissions/b8a98a42-a2a8-4df2-8b2b-3153a2fe0ea4

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Statements_HeckeInFamilies_GenericMemChart
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_9a.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqOneOfAppLESectionEqOne
import Definitions.hex_60.hex_77.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SmoothGeometricallyIntegralAbLocusTensorObj
import Definitions.hex_58.hex_03.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenOfRigid
import Definitions.hex_be.hex_61.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CubicalStructureAndSymmetricOfCubeGen
import Definitions.hex_99.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabMapOfLbIso
import Definitions.hex_0c.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGlueTwo
import Definitions.hex_b0.hex_22.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MemOfMemImage
import Definitions.hex_d5.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTripleGlueTwoOpens
import Theorems.hex_ca.hex_bf.Thm_GlobalTheory_TripleGlue_cls_cubeLB
import Theorems.hex_e9.hex_09.Thm_GlobalTheory_TripleGlue_isLB_cubeLB
import Theorems.hex_95.hex_bd.Thm_GlobalTheory_TripleGlue_pull_cub
import Theorems.hex_36.hex_ca.Thm_GlobalTheory_TripleGlue_pull_cub_push
import Theorems.hex_a7.hex_93.Thm_GlobalTheory_TripleGlue_exists_lift
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_57.hex_ab.Thm_GlobalTheory_GroupGlue_MulCompat_inv
import Theorems.hex_e5.hex_34.Thm_GlobalTheory_GroupGlue_exists_lift
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
open GlobalTheory GlobalTheory.TripleGlue
open GlobalTheory.CechPic
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.TripleGlue
theorem _root_.solution {X : Scheme.{0}} {W : X.Opens} {G : Over X} [GrpObj G] [IsCommMonObj G]
    (a : OAct (𝓞 E) G) (c : Pic G.left) (t : SAB H W.toScheme) {ψ : t.G.left ⟶ G.left}
    (gp : IsGrpPullback t.G G W.ι ψ) (ha : ∀ x, (t.act.act x).left ≫ ψ = ψ ≫ (a.act x).left)
    (hc : pull ψ c = cls t.PP.L t.PP.isLB) :
    pull ((G3 G).hom ⁻¹ᵁ W).ι (cub (x3 G) c) = 0 ∧
    pull (G.hom ⁻¹ᵁ W).ι (c - pull (GrpObj.inv (X := G)).left c) = 0 ∧
    (∀ b, pull ((G ⊗ G).hom ⁻¹ᵁ W).ι
      (cub ![fst G G ≫ a.act b, snd G G] c - cub ![fst G G, snd G G ≫ a.act (H.bar b)] c) = 0) ∧
    pull (G.hom ⁻¹ᵁ W).ι (c - cub ![𝟙 G, a.act H.w0] c) = 0 := by
  have pa : ∀ {T : Over W.toScheme} (x : T ⟶ t.G) b,
      pushPt gp.1.w (x ≫ t.act.act b) = pushPt gp.1.w x ≫ a.act b := fun x b =>
    Over.OverMorphism.ext (by
      show (x.left ≫ _) ≫ _ = (x.left ≫ _) ≫ _
      rw [Category.assoc, ha, Category.assoc])
  obtain ⟨u, hu⟩ := exists_lift gp.1 (𝟙 G)
  have hu' : u.left ≫ ψ = (G.hom ⁻¹ᵁ W).ι := (congrArg (fun z => z.left) hu).trans (Category.comp_id _)
  have hp : pull (G.hom ⁻¹ᵁ W).ι c = pull u.left (cls t.PP.L t.PP.isLB) := by rw [← hu', pull_comp, hc]
  refine ⟨?_, ?_, fun b => ?_, ?_⟩
  · choose x' hx' using fun i => exists_lift gp.1 (x3 G i)
    have e₁ := pull_cub_push gp x' _ _ hx' c
    have e₂ := pull_cub (lift (x' 0) (lift (x' 1) (x' 2))) (x3 t.G) (cls t.PP.L t.PP.isLB)
    have e₃ : cub (x3 t.G) (cls t.PP.L t.PP.isLB) = 0 :=
      (cls_cubeLB _ _ (isLB_cubeLB _ t.PP.isLB)).symm.trans ((cls_eq_zero_iff _).2 ⟨t.cub.t, t.cub.isGen⟩)
    have e₄ : (fun i => lift (x' 0) (lift (x' 1) (x' 2)) ≫ x3 t.G i) = x' := by
      funext i
      fin_cases i <;> simp [x3]
    rw [e₃, map_zero, e₄, ← hc] at e₂
    exact e₁.trans e₂.symm
  · obtain ⟨_, w, hw, -⟩ := t.sym
    have e₁ : cls t.PP.L t.PP.isLB = pull (GrpObj.inv (X := t.G)).left (cls t.PP.L t.PP.isLB) :=
      (cls_eq_iff _ (pull_isLB t.PP.isLB _)).2 ⟨w, hw⟩
    have e₂ : (GrpObj.inv (X := t.G)).left ≫ ψ = ψ ≫ (GrpObj.inv (X := G)).left := by
      have e := congrArg (fun z => z.left) (map_inv (pushHom gp t.G) (𝟙 t.G))
      simpa [pushHom, pushPt, Hom.inv_def] using e
    rw [map_sub, ← pull_comp, ← hu', Category.assoc, ← e₂, pull_comp, pull_comp, pull_comp, hc, ← e₁, sub_self]
  · obtain ⟨x, hx⟩ := exists_lift gp.1 (fst G G)
    obtain ⟨y, hy⟩ := exists_lift gp.1 (snd G G)
    have e₁ := pull_cub_push gp ![x ≫ t.act.act b, y] ![fst G G ≫ a.act b, snd G G] (partι _ W) (fun i => by
      fin_cases i
      · exact (pa _ _).trans (by rw [hx]; exact Category.assoc _ _ _)
      · exact hy) c
    have e₂ := pull_cub_push gp ![x, y ≫ t.act.act (H.bar b)] ![fst G G, snd G G ≫ a.act (H.bar b)] (partι _ W)
      (fun i => by
        fin_cases i
        · exact hx
        · exact (pa _ _).trans (by rw [hy]; exact Category.assoc _ _ _)) c
    have e₃ := congrArg (pull (lift x y).left) ((cls_cubeLB _ t.PP.isLB _).symm.trans
      (((cls_eq_iff (isLB_cubeLB _ t.PP.isLB) (isLB_cubeLB _ t.PP.isLB)).2 (t.adj b)).trans
        (cls_cubeLB _ t.PP.isLB _)))
    have f₁ : (fun i => lift x y ≫ ![fst t.G t.G ≫ t.act.act b, snd t.G t.G] i) = ![x ≫ t.act.act b, y] := by
      funext i
      fin_cases i <;> simp
    have f₂ : (fun i => lift x y ≫ ![fst t.G t.G, snd t.G t.G ≫ t.act.act (H.bar b)] i) =
        ![x, y ≫ t.act.act (H.bar b)] := by
      funext i
      fin_cases i <;> simp
    rw [pull_cub, pull_cub, f₁, f₂, ← hc] at e₃
    rw [map_sub, sub_eq_zero]
    exact e₁.trans (e₃.trans e₂.symm)
  · have e₁ := pull_cub_push gp ![u, u ≫ t.act.act H.w0] ![𝟙 G, a.act H.w0] (partι _ W) (fun i => by
      fin_cases i
      · exact hu
      · exact (pa _ _).trans (by rw [hu]; simp)) c
    have e₃ := congrArg (pull u.left)
      (((cls_eq_iff t.PP.isLB (isLB_cubeLB _ t.PP.isLB)).2 t.prim).trans (cls_cubeLB _ t.PP.isLB _))
    have f₁ : (fun i => u ≫ ![𝟙 t.G, t.act.act H.w0] i) = ![u, u ≫ t.act.act H.w0] := by
      funext i
      fin_cases i <;> simp
    rw [pull_cub, f₁] at e₃
    rw [hc] at e₁
    rw [map_sub, sub_eq_zero, hp]
    exact e₃.trans e₁.symm
end GlobalTheory.TripleGlue
