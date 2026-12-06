-- Prove2me | solution 2 for GlobalTheory.ZH.CubeRootAut.hypS_of_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:41:22.582419+00:00
-- url     : https://prove2.me/submissions/010f36d1-a08b-47c5-9931-79407ef3b5a5

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_17.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_RigGen
import Definitions.hex_d6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulEllTheta
import Definitions.hex_f6.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsVariableChangeEisensteinCurve
import Definitions.hex_4e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LocZeroTranslDiffComp
import Definitions.hex_56.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HypSEisensteinCurve
import Theorems.hex_cd.hex_8a.Thm_GlobalTheory_ZH_CubeRootAut_cubeCls_pair
import Theorems.hex_b2.hex_f8.Thm_GlobalTheory_ZH_CubeRootAut_cubeCls_triple
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_01.hex_b8.Thm_GlobalTheory_CechPic_pull_id
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_dc.hex_af.Thm_GlobalTheory_EffCartierData_pull_comp
import Theorems.hex_2d.hex_bc.Thm_GlobalTheory_EffCartierData_pull_id
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_e1.hex_9c.Thm_GlobalTheory_TripleProd_cls_cubeLB
import Theorems.hex_12.hex_08.Thm_GlobalTheory_TripleProd_pull_cubeCls
import Theorems.hex_36.hex_37.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_affineX
import Theorems.hex_d6.hex_3c.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_affineY
import Theorems.hex_02.hex_14.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_algebraMap
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_dc.hex_75.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_apply
import Theorems.hex_e2.hex_74.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_symm_zeroOver
import Theorems.hex_2f.hex_e2.Thm_GlobalTheory_WeierstrassCurve_ellPolAV_g
import Theorems.hex_4f.hex_1f.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_some
import Theorems.hex_cf.hex_a0.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_toAffineLift
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_zero
import Theorems.hex_b8.hex_fe.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_algebraMap
import Theorems.hex_1d.hex_91.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_originW
import Theorems.hex_4c.hex_dc.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_originZ
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_75.hex_29.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_apply
import Theorems.hex_cc.hex_23.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_symm_zeroOver
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.WeierstrassCurve.ellPolAV_g
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_some
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_toAffineLift
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_zero
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.CubeRootAut
open GlobalTheory.CechPic GlobalTheory.TripleProd GlobalTheory.WeierstrassCurve GlobalTheory.CMCurve GlobalTheory.AddLaw
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G]
namespace GlobalTheory.ZH.CubeRootAut
theorem _root_.solution {L : LB G.left} (hL : L.IsLB) (h0 : Rigidified G L)
    (hΘ : ∃ t : LB.Gen (Theta G L), t.IsGen) (w wd : G ⟶ G) [IsMonHom w] [IsMonHom wd]
    (hsum : w * wd = 𝟙 G) (hcomp : wd ≫ w = 𝟙 G) (hw : pull w.left (cls L hL) = cls L hL)
    (hι : pull (ι[G]).left (cls L hL) = cls L hL) : HypS G L := by
  have qw : ∀ {T : Over S} (x : T ⟶ G), pull (x ≫ w).left (cls L hL) = pull x.left (cls L hL) := fun x => by
    rw [Over.comp_left, pull_comp, hw]
  have qwd : ∀ {T : Over S} (x : T ⟶ G), pull (x ≫ wd).left (cls L hL) = pull x.left (cls L hL) := fun x => by
    rw [← qw, Category.assoc, hcomp, Category.comp_id]
  have qι : ∀ {T : Over S} (x : T ⟶ G), pull (x⁻¹).left (cls L hL) = pull x.left (cls L hL) := fun x => by
    rw [Hom.inv_def, Over.comp_left, pull_comp, hι]
  have q1 : ∀ T : Over S, pull (1 : T ⟶ G).left (cls L hL) = 0 := fun T => by
    have e : pull (η[G]).left (cls L hL) = 0 := (cls_eq_zero_iff (pull_isLB hL _)).2 h0
    rw [Hom.one_def, Over.comp_left, pull_comp, e, map_zero]
  have qid : pull (𝟙 G : G ⟶ G).left (cls L hL) = cls L hL := pull_id _
  have hwd : pull wd.left (cls L hL) = cls L hL := by
    have := qwd (𝟙 G)
    rwa [Category.id_comp, qid] at this
  have cube : cubeCls ![𝟙 G, w, w⁻¹] (cls L hL) = 0 := by
    have h : cubeCls (x3 G) (cls L hL) = 0 := (cls_cubeLB _ hL).symm.trans ((cls_eq_zero_iff _).2 hΘ)
    rw [pull_cubeCls (lift (𝟙 G) (lift w w⁻¹)) (x3 G) _ _ (fun i => by fin_cases i <;> simp [x3]), h, map_zero]
  have e₁ : 𝟙 G * w⁻¹ = wd := by rw [← hsum, _root_.mul_comm w wd, mul_inv_cancel_right]
  rw [cubeCls_triple, mul_inv_cancel_right, e₁, mul_inv_cancel, q1, qι, qid, hw, hwd] at cube
  refine ⟨w, wd, inferInstance, inferInstance, hsum, (cls_eq_iff hL (LB.isLB_linComb hL _ _)).1 ?_,
    (cls_eq_iff (LB.isLB_linComb hL _ _) (LB.isLB_linComb hL _ _)).1 ?_⟩
  · refine Eq.trans ?_ (cls_cubeLB _ hL).symm
    rw [cubeCls_pair, q1, qid, hw]
    refine sub_eq_zero.1 (Eq.trans ?_ cube)
    abel
  · refine (cls_cubeLB _ hL).trans (Eq.trans ?_ (cls_cubeLB _ hL).symm)
    have e₂ : (fst G G * (snd G G ≫ wd)) ≫ w = (fst G G ≫ w) * snd G G := by
      rw [MonObj.mul_comp, Category.assoc, hcomp, Category.comp_id]
    rw [cubeCls_pair, cubeCls_pair, ← e₂, qw, qw, qwd]
end GlobalTheory.ZH.CubeRootAut
