-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.GtI.tau_i
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T06:35:46.113837+00:00
-- url     : https://prove2.me/submissions/7e0161da-fe51-40aa-820e-8b1e9861982f

import Mathlib
import Definitions.hex_26.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_DegUnif
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_17.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionEmbeddingGeometricPoints
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomBaseChangeBijectiveOfLeNilradical
import Definitions.hex_c6.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBCorr
import Definitions.hex_dd.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_TangentLinearity_ResEqOfResEq
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_ea.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UniformizationThickeningCompat
import Theorems.hex_c3.hex_05.Thm_GlobalTheory_CompanionTheory_Ar_BT_GtI_eq_of_corr_constGen
import Theorems.hex_1a.hex_4f.Thm_GlobalTheory_CompanionTheory_Ar_BT_GtI_t_torus
import Theorems.hex_a4.hex_72.Thm_P2M_GlobalTheory_CompanionTheory_Ar_BT_GtI_t_torus__98a4e5da413c
import Theorems.hex_85.hex_23.Thm_GlobalTheory_CompanionTheory_Ar_BT_GtI_tau_hom
import Theorems.hex_6c.hex_3d.Thm_GlobalTheory_CompanionTheory_Ar_BT_GtI_tau_chi
import Theorems.hex_67.hex_6a.Thm_GlobalTheory_CompanionTheory_Ar_BT_GtI_pullTop_val
import Theorems.hex_1b.hex_2b.Thm_GlobalTheory_CompanionTheory_Ar_BT_GtI_one_fst
import Theorems.hex_a8.hex_24.Thm_P2M_GlobalTheory_CompanionTheory_Ar_BT_GtI_one_fst__1781f35e3edb
import Theorems.hex_cd.hex_7a.Thm_GlobalTheory_CompanionTheory_Ar_BT_GtI_exists_lift_pullback
import Theorems.hex_06.hex_3a.Thm_GlobalTheory_CompanionTheory_Ar_BT_GtI_pG_left
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_34.hex_56.Thm_GlobalTheory_AdicColimit_IsAdicColimit_hom_ext
import Theorems.hex_98.hex_34.Thm_GlobalTheory_BaseExpansionExists_pG_left
import Theorems.hex_5a.hex_ee.Thm_GlobalTheory_CoverGlue_hom_ext
import Theorems.hex_a9.hex_d5.Thm_GlobalTheory_FormalValue_HasCoords_val_eq
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_38.hex_0f.Thm_GlobalTheory_GenScheme_hom_ext
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_de.hex_65.Thm_GlobalTheory_KS_AdjDlog_thick
import Theorems.hex_17.hex_8c.Thm_GlobalTheory_KS_InvHom_thick
import Theorems.hex_56.hex_53.Thm_GlobalTheory_KernelYoneda_hom_ext
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_6d.hex_a3.Thm_GlobalTheory_MatchCoord_MeetsOpens_hom_ext
import Theorems.hex_27.hex_82.Thm_GlobalTheory_OneBasis_ShortSum_val_eq
import Theorems.hex_3b.hex_89.Thm_GlobalTheory_PointwiseRegular_hom_ext
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_23.hex_94.Thm_GlobalTheory_PullLinear_pG_left
import Theorems.hex_07.hex_d9.Thm_GlobalTheory_QuotientDescent_hom_ext
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_ef.hex_96.Thm_GlobalTheory_SS_ArcInf_IsChart_hom_ext
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_ce.hex_ad.Thm_GlobalTheory_SS_Translates_val_eq
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_fd.hex_0a.Thm_GlobalTheory_Specialise_LocAt_hom_ext
import Theorems.hex_60.hex_26.Thm_GlobalTheory_SplitTorus_charUnit_val
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_db.hex_bd.Thm_GlobalTheory_Toroidal_IsMonomial_tau
import Theorems.hex_7c.hex_72.Thm_GlobalTheory_TorusInvariance_pullTop_val
import Theorems.hex_d3.hex_9b.Thm_GlobalTheory_TorusUnit_charUnit_val
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_a7.hex_4b.Thm_GlobalTheory_UnifCompare_pG_left
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ZH_RatModel_IsHom_comp_id
import Theorems.hex_39.hex_d0.Thm_GlobalTheory_ZM_SFam_hom_ext
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0e.hex_d5.Thm_ReciprocityTheory_ChartRestriction_G_DVR_corr_pullGen
import Theorems.hex_12.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_DVR_corr_pullGen_of_eq
import Theorems.hex_a2.hex_54.Thm_ReciprocityTheory_ChartRestriction_G_DVR_corr_symm
import Theorems.hex_8b.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_DVR_corr_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_53.hex_b5.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_ZeroLinearity_corr_pull_comp
import Theorems.hex_55.hex_5d.Thm_ReciprocityTheory_ChartRestriction_G_Semi_TorusInj_charUnit_val
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar.BT ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.GtI
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Out.TLinPf.ZeroLinearity
open ReciprocityTheory.ChartRestriction.G.Semi.Rosenlicht
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
namespace GlobalTheory.CompanionTheory.Ar.BT.GtI
theorem _root_.solution (U : UnifPre I D A G) (e : ℕ) :
    tau R I e D.toPre.X ≫ (U.gt (e + 1)).i.left = (U.gt e).i.left ≫ thickMap R I e G := by
  have hL : D.toPre.P.L.IsLB := D.toPre.P.isLB
  have hi' := Over.w (U.gt (e + 1)).i
  have hsnd : (tau R I e D.toPre.X ≫ (U.gt (e + 1)).i.left) ≫ pullback.snd G.hom (thick R I (e + 1)) =
      (splitTorus (Spec (CommRingCat.of (R ⧸ I ^ (e + 1)))) D.toPre.X).hom ≫ thickTrans R I e := by
    rw [Category.assoc]
    exact (congrArg (tau R I e D.toPre.X ≫ ·) hi').trans (tau_hom R I e D.toPre.X)
  obtain ⟨ii, hii⟩ := exists_lift_pullback G (thick R I e)
    (splitTorus (Spec (CommRingCat.of (R ⧸ I ^ (e + 1)))) D.toPre.X)
    ((tau R I e D.toPre.X ≫ (U.gt (e + 1)).i.left) ≫ pullback.fst G.hom (thick R I (e + 1))) (by
      rw [Category.assoc, pullback.condition, ← Category.assoc, hsnd, Category.assoc, thickTrans_comp])
  have hthick : ii.left ≫ thickMap R I e G = tau R I e D.toPre.X ≫ (U.gt (e + 1)).i.left := by
    apply pullback.hom_ext
    · have h : thickMap R I e G ≫ pullback.fst G.hom (thick R I (e + 1)) = pullback.fst G.hom (thick R I e) :=
        (pullback.lift_fst _ _ _).trans (Category.comp_id _)
      rw [Category.assoc, h, hii]
    · have h : thickMap R I e G ≫ pullback.snd G.hom (thick R I (e + 1)) =
          pullback.snd G.hom (thick R I e) ≫ thickTrans R I e := pullback.lift_snd _ _ _
      rw [Category.assoc, h, hsnd, ← Category.assoc]
      exact congrArg (· ≫ thickTrans R I e) (Over.w ii)
  have hq : ii ≫ (U.gt e).q = toUnit _ ≫ η[thickObj R I e D.toPre.P.A] := by
    apply Tors.hom_ext_pull
    have h1 : (ii ≫ (U.gt e).q).left ≫ pullback.fst D.toPre.P.A.hom (thick R I e) =
        ii.left ≫ (U.gt e).pG.left := by
      rw [pG_left, Over.comp_left, Category.assoc]
    have h2 : (U.gt (e + 1)).i.left ≫ (U.gt (e + 1)).pG.left =
        (splitTorus (Spec (CommRingCat.of (R ⧸ I ^ (e + 1 + 1)))) D.toPre.X).hom ≫ thick R I (e + 1) ≫
          η[D.toPre.P.A].left := by
      rw [pG_left, ← Category.assoc, ← Over.comp_left]
      exact one_fst' _ _ _ _ (U.gt (e + 1)).isKernel.w
    rw [h1, ← U.gt_q e, reassoc_of% hthick, h2, one_fst, reassoc_of% (tau_hom R I e D.toPre.X),
      reassoc_of% (thickTrans_comp R I e)]
  let δ := (U.gt e).isKernel.lift ii (toUnit _) hq
  have hδ : δ ≫ (U.gt e).i = ii := (U.gt e).isKernel.lift_fst _ _ _
  have hval : ∀ χ : D.toPre.X, GlobalTheory.SplitTorus.val δ χ = GlobalTheory.SplitTorus.val (𝟙 _) χ := fun χ => by
    have c1 := t_torus (U.gt e) χ δ
    have c2 := t_torus' (U.gt (e + 1)) χ (tau R I e D.toPre.X)
    have c3 := corr_pullGen (U.gt_t e χ) ii.left
    have c4 := corr_pull_comp D.toPre.P.L ((U.gt (e + 1)).t χ) (thickMap R I e G) ii.left _ hthick
    have c5 := corr_pullGen_of_eq ((U.gt e).t χ) ((U.gt e).t_gen χ) (δ ≫ (U.gt e).i).left ii.left
      (congrArg (fun z => z.left) hδ)
    have e1 := eq_of_corr_constGen D.toPre.P.L (corr_trans hL (corr_symm c1) (corr_trans hL c5
      (corr_trans hL (corr_symm c3) (corr_trans hL c4 c2))))
    have e2 := congrArg Units.val e1
    rw [pullTop_val, pullTop_val, GlobalTheory.SplitTorus.charUnit_val, GlobalTheory.SplitTorus.charUnit_val, tau_chi] at e2
    rw [GlobalTheory.SplitTorus.val_eq, GlobalTheory.SplitTorus.val_id, e2]
  have hδ1 : δ = 𝟙 _ := GlobalTheory.SplitTorus.hom_ext hval
  rw [hδ1, Category.id_comp] at hδ
  rw [hδ, hthick]
end GlobalTheory.CompanionTheory.Ar.BT.GtI
