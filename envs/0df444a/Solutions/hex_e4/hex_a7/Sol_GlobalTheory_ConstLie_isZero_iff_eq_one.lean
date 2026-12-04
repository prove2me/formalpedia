-- Prove2me | solution 1 for GlobalTheory.ConstLie.isZero_iff_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:52:06.451159+00:00
-- url     : https://prove2.me/submissions/51e2bc25-12b6-4cbc-9199-6a6f36e98d01

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_6e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsGtPtGenRelRField
import Definitions.hex_2a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstantTangentEqFormalPointTransported
import Definitions.hex_ca.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstantTangentReductionEqOrigin
import Definitions.hex_cc.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueTorusExtensionPointOfGroupPoint
import Definitions.hex_f6.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueConstantTangentVectorsAlongArc
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_05.hex_63.Thm_GlobalTheory_CompletePoint_corr_of_thick
import Theorems.hex_82.hex_c7.Thm_GlobalTheory_ConstTan_fst_dualMapR
import Theorems.hex_cc.hex_d6.Thm_GlobalTheory_ConstTan_fst_jet
import Theorems.hex_65.hex_c6.Thm_GlobalTheory_ConstTan_snd_dualMapR
import Theorems.hex_a2.hex_36.Thm_GlobalTheory_ConstTan_snd_jet
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_52.hex_04.Thm_GlobalTheory_FormalPoint_IsPointOf_comp_fstG_eq
import Theorems.hex_03.hex_b2.Thm_GlobalTheory_FormalPoint_isPointOf_iff
import Theorems.hex_88.hex_59.Thm_GlobalTheory_FormalPoint_isPointOf_one
import Theorems.hex_20.hex_38.Thm_GlobalTheory_FormalPoint_map_mul_fstG
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_28.hex_88.Thm_GlobalTheory_TorusCoord_im_one
import Theorems.hex_e8.hex_d8.Thm_GlobalTheory_TorusCoord_val_unit
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_83.hex_62.Thm_GlobalTheory_hom_ext_of_isHausdorff
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_88.hex_56.Thm_P2M_GlobalTheory_CompletePoint_prod_gt_T_c59e414e56f6
import Theorems.hex_a7.hex_6d.Thm_P2M_GlobalTheory_FormalPoint_prod_gt_T_73e3086d88df
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ConstTan.fst_dualMapR
attribute [local simp] GlobalTheory.ConstTan.fst_jet
attribute [local simp] GlobalTheory.ConstTan.snd_dualMapR
attribute [local simp] GlobalTheory.ConstTan.snd_jet
attribute [local simp] GlobalTheory.Conv.coe_expandConv
attribute [local simp] GlobalTheory.Conv.coe_expandConvLaurent
attribute [local simp] GlobalTheory.Conv.evLoc_algebraMap
attribute [local simp] GlobalTheory.Conv.expandConv_u
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open GlobalTheory GlobalTheory.ConstLie
open MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Chart (dualMapR)
open GlobalTheory.ConstTan GlobalTheory.FormalPoint
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {I : Ideal R} [IsHausdorff I R] {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] {U : UnifPre I D A G}
namespace GlobalTheory.ConstLie
theorem _root_.solution {g : GtPt D.toPre (Over.mk (𝟙 (Sp R)))} {x : Over.mk (𝟙 (Sp R)) ⟶ G}
    (hx : IsPointOf U g x) : g.IsZero ↔ x = 1 := by
  constructor
  · intro h
    refine Over.OverMorphism.ext (hom_ext_of_isHausdorff I fun e => ?_)
    have w : (thick R I e ≫ x.left) ≫ G.hom = 𝟙 _ ≫ thick R I e := by
      rw [Category.assoc, Over.w x, Category.id_comp]; exact Category.comp_id _
    have hy : pullback.lift _ _ w ≫ (fstG I e G).left = thick R I e ≫ x.left := pullback.lift_fst _ _ _
    exact hy.symm.trans ((isPointOf_one U h).comp_fstG_eq (hx e _ _ _ hy))
  · rintro rfl
    rw [isPointOf_iff] at hx
    have H : ∀ e, thick R I e ≫ g.b.left = thick R I e ≫ (1 : Over.mk (𝟙 (Sp R)) ⟶ D.toPre.P.A).left ∧
        ∀ χ z J, Good D.toPre.P.L z J → val (g.s χ) (thick R I e) z J = 1 := fun e => by
      let Z : Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1)))) := Over.mk (𝟙 _)
      let r : (Over.map (thick R I e)).obj Z ⟶ Over.mk (𝟙 (Sp R)) :=
        Over.homMk (thick R I e) ((Category.comp_id _).trans (Category.id_comp _).symm)
      have h1 : (Over.map (thick R I e)).map (1 : Z ⟶ thickObj R I e G) ≫ fstG I e G = 1 := by
        have := map_mul_fstG (1 : Z ⟶ thickObj R I e G) 1
        rw [_root_.mul_one] at this
        exact mul_eq_left.1 this.symm
      obtain ⟨h₁, h₂⟩ := hx e Z r 1 (h1.trans (MonObj.comp_one r).symm)
      rw [TorusCoord.im_one] at h₁
      exact ⟨congrArg (fun q => q.left) (h₁.symm.trans (MonObj.comp_one r).symm), fun χ z J hJ =>
        (h₂ χ z J hJ).symm.trans (TorusCoord.val_unit (U.gt e) χ (Z := Z) (z := z) hJ)⟩
    have hb : g.b = 1 := Over.OverMorphism.ext (hom_ext_of_isHausdorff I fun e => (H e).1)
    refine ⟨hb, fun χ => CompletePoint.corr_of_thick I D.toPre.P.isLB (fun V _ f => ?_) (g.isGen χ)
      (fun _ _ => (map_one _).trans
        ((congrArg₂ (· * ·) (Fintype.prod_empty _) (map_one _)).trans (_root_.mul_one _)).symm)
      fun e z J hJ => ((H e).2 χ z J hJ).trans (val_one _).symm⟩
    have p := prod_gtφT (𝟙 _) g.b χ f
    simp only [Over.id_left, Category.id_comp] at p
    refine p.trans ?_
    rw [hb, _root_.mul_one]
    simp
end GlobalTheory.ConstLie
