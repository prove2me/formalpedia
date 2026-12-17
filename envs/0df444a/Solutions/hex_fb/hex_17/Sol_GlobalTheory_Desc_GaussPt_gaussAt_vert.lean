-- Prove2me | solution 1 for GlobalTheory.Desc.GaussPt.gaussAt_vert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:36:50.389757+00:00
-- url     : https://prove2.me/submissions/82555ac8-9345-470f-a122-ef009118574d

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_69.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoheightLeOneOfFlat
import Definitions.hex_bf.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussAtCompAlg
import Definitions.hex_32.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FnOfPreimageMemSpanBy
import Definitions.hex_af.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeDescentDataChartsCommonStatement
import Definitions.hex_0c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussAtHeightOneVerticalPointStatement
import Definitions.hex_0d.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIndepDenom
import Definitions.hex_e5.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierSectionsFlatBaseChangeLinearlyDisjointStatement
import Definitions.hex_90.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussPropertyCodimOneChartHeightOnePrime
import Theorems.hex_0d.hex_df.Thm_GlobalTheory_Desc_GaussPt_gaussAt_pullback
import Theorems.hex_62.hex_56.Thm_GlobalTheory_Desc_GaussPt_linDisj_pullback
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_0d.hex_20.Thm_GlobalTheory_AffineThickening_IsCoboundary_add
import Theorems.hex_46.hex_ad.Thm_GlobalTheory_AffineThickening_IsCoboundary_mul
import Theorems.hex_3e.hex_47.Thm_GlobalTheory_AffineThickening_Lifts_add
import Theorems.hex_d1.hex_73.Thm_GlobalTheory_AffineThickening_Lifts_mul
import Theorems.hex_1e.hex_7c.Thm_GlobalTheory_AmpleBasis_Extends_add
import Theorems.hex_23.hex_b9.Thm_GlobalTheory_AmpleBasis_Extends_mul
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_fc.hex_b2.Thm_GlobalTheory_ArcDataDescent_exists_common_field
import Theorems.hex_42.hex_d1.Thm_GlobalTheory_BddArc_AbsSumAt_mul
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_d9.hex_2e.Thm_GlobalTheory_Cartier_regAt_zero
import Theorems.hex_6e.hex_dd.Thm_GlobalTheory_CommonField_exists_common_field
import Theorems.hex_f1.hex_9f.Thm_GlobalTheory_Desc_GaussComp_gaussAt_comp
import Theorems.hex_72.hex_00.Thm_GlobalTheory_Desc_GaussDown_gaussAt_descent
import Theorems.hex_97.hex_a3.Thm_GlobalTheory_Desc_GaussDvr_cst_injective
import Theorems.hex_d6.hex_ce.Thm_GlobalTheory_Desc_GaussPt_coheight_le_one_iff
import Theorems.hex_9c.hex_41.Thm_GlobalTheory_Desc_GaussPt_coheight_le_one_of_flat
import Theorems.hex_fd.hex_8e.Thm_GlobalTheory_Desc_GaussPt_comp_cst
import Theorems.hex_62.hex_a4.Thm_GlobalTheory_Desc_GaussPt_cst_injective
import Theorems.hex_bb.hex_db.Thm_GlobalTheory_Desc_GaussPt_dvr_of_height
import Theorems.hex_0f.hex_84.Thm_GlobalTheory_Desc_GaussPt_eq_of_coheight_le_one
import Theorems.hex_a8.hex_e1.Thm_GlobalTheory_Desc_GaussPt_exists_common_field
import Theorems.hex_48.hex_1b.Thm_GlobalTheory_Desc_GaussPt_height_le_of_map
import Theorems.hex_dc.hex_7a.Thm_GlobalTheory_Desc_GaussPt_height_le_one
import Theorems.hex_22.hex_79.Thm_GlobalTheory_Desc_GaussPt_injective_of_flat
import Theorems.hex_37.hex_55.Thm_GlobalTheory_Desc_GaussPt_preimage_regSet
import Theorems.hex_15.hex_8c.Thm_GlobalTheory_Desc_GaussPt_regAt_cst
import Theorems.hex_1b.hex_8d.Thm_GlobalTheory_Desc_GaussPt_ringKrullDim_eq_one
import Theorems.hex_83.hex_4e.Thm_GlobalTheory_Desc_GaussPt_spanBy_smul
import Theorems.hex_b6.hex_12.Thm_GlobalTheory_Desc_subset_spanBy
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_6b.hex_c0.Thm_GlobalTheory_DvrModel_isDiscreteValuationRing_stalk_generic
import Theorems.hex_4e.hex_15.Thm_GlobalTheory_DvrModel_mem_range_special
import Theorems.hex_aa.hex_61.Thm_GlobalTheory_EndCalc_Rep_mul
import Theorems.hex_42.hex_82.Thm_GlobalTheory_EndOnTorsion_IsLocus_add
import Theorems.hex_5a.hex_05.Thm_GlobalTheory_Ex_Arch_Dict_IsPt_add
import Theorems.hex_92.hex_6a.Thm_GlobalTheory_Ex_NumD_Hom_Rel_mul
import Theorems.hex_3d.hex_58.Thm_GlobalTheory_Ex_TwNest_Mult_mul
import Theorems.hex_80.hex_f4.Thm_GlobalTheory_FamGerm_Pt1_Transl_mul
import Theorems.hex_e2.hex_81.Thm_GlobalTheory_FamSiegel_proper
import Theorems.hex_58.hex_56.Thm_GlobalTheory_FamilyModel_injective_of_flat
import Theorems.hex_f0.hex_d0.Thm_GlobalTheory_FinEt_IsSplitOfRank_of_isPullback
import Theorems.hex_31.hex_60.Thm_GlobalTheory_FormalPoint_IsPointOf_mul
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_e1.hex_51.Thm_GlobalTheory_FrameCmp_Rel_mul
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_fe.hex_7d.Thm_GlobalTheory_FrameFinite_Det_mul
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_87.hex_ea.Thm_GlobalTheory_GeneratorLaw_Rep_mul
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_f8.hex_ff.Thm_GlobalTheory_IsAffineQuotient_of_isPullback
import Theorems.hex_6e.hex_53.Thm_GlobalTheory_JetSer_IsFPt_mul
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_67.hex_52.Thm_GlobalTheory_KS_IsCob_add
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_e0.hex_da.Thm_GlobalTheory_LiftsToDetOne_mul
import Theorems.hex_b0.hex_d8.Thm_GlobalTheory_LiftsToSymplectic_mul
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_37.hex_05.Thm_GlobalTheory_MatchTerm_Cl_add
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_8b.hex_91.Thm_GlobalTheory_MultiHilbert_EventuallyPoly_add
import Theorems.hex_5e.hex_44.Thm_GlobalTheory_NormIntegers_ringKrullDim_eq_one
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_4a.hex_95.Thm_GlobalTheory_QBox_SV_mul
import Theorems.hex_2b.hex_c3.Thm_GlobalTheory_RatPointConn_of_isPullback
import Theorems.hex_c9.hex_7f.Thm_GlobalTheory_RelExp_HolAt_mul
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_3a.hex_45.Thm_GlobalTheory_Retract_flat
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_ab.hex_1c.Thm_GlobalTheory_RigidGeneric_Agr_mul
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_80.hex_9f.Thm_GlobalTheory_RigidGeneric_Pulls_mul
import Theorems.hex_f7.hex_2b.Thm_GlobalTheory_SS_ArcInf_Red_mul
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_0a.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_mul
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_39.hex_7d.Thm_GlobalTheory_SecRingIso_FnCorresp_add
import Theorems.hex_1b.hex_ef.Thm_GlobalTheory_SecRingIso_FnCorresp_mul
import Theorems.hex_02.hex_1d.Thm_GlobalTheory_SecRingIso_IsQuot_add
import Theorems.hex_28.hex_9f.Thm_GlobalTheory_SecRingIso_IsQuot_mul
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cf.hex_87.Thm_GlobalTheory_Serre_IsTensor_flat
import Theorems.hex_60.hex_99.Thm_GlobalTheory_Specialise_Specializes_mul
import Theorems.hex_a2.hex_5d.Thm_GlobalTheory_Specialise_Specializes_of_isPullback
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_90.hex_6e.Thm_GlobalTheory_SqZero_IsLiftAlong_mul
import Theorems.hex_0c.hex_9c.Thm_GlobalTheory_SymFrame_HasGen_mul
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_b6.hex_8d.Thm_GlobalTheory_T_abelianSchemeDescentData_charts_common
import Theorems.hex_2d.hex_a3.Thm_GlobalTheory_T_cartierSections_flat_baseChange_linearlyDisjoint
import Theorems.hex_c1.hex_25.Thm_GlobalTheory_T_gauss_at_height_one_vertical_point
import Theorems.hex_9c.hex_f1.Thm_GlobalTheory_TauTwist_IsScalarForm_mul
import Theorems.hex_00.hex_33.Thm_GlobalTheory_ThetaBundleSym_HasFactor_mul
import Theorems.hex_7e.hex_d0.Thm_GlobalTheory_ThetaCompare_Reg_mul
import Theorems.hex_12.hex_17.Thm_GlobalTheory_ThetaFn_IsFnT_add
import Theorems.hex_e6.hex_9d.Thm_GlobalTheory_ThetaModelGroup_RegAt_mul
import Theorems.hex_ea.hex_5a.Thm_GlobalTheory_ThickIso_Rel_mul
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_e4.hex_05.Thm_GlobalTheory_TorusCube_HasVal_mul
import Theorems.hex_1e.hex_40.Thm_GlobalTheory_TorusElliptic_Rapid_mul
import Theorems.hex_a8.hex_37.Thm_GlobalTheory_TwistZero_Triv_mul
import Theorems.hex_77.hex_55.Thm_GlobalTheory_UT_CoefField_HE_mul
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_e1.hex_a1.Thm_GlobalTheory_UT_CoefVal_HV_mul
import Theorems.hex_f8.hex_69.Thm_GlobalTheory_UT_PhiOrder_Rep_mul
import Theorems.hex_e7.hex_3b.Thm_GlobalTheory_UT_SymFrame_GRep_mul
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_UU_BoxSec_Rep_mul
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_3a.hex_52.Thm_GlobalTheory_UnivBasisMove_Rel_add
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_da.hex_85.Thm_GlobalTheory_VolBasic_Eff_add
import Theorems.hex_4e.hex_65.Thm_GlobalTheory_VolPoly_Emb_mul
import Theorems.hex_28.hex_04.Thm_GlobalTheory_VolPoly_HasFormSystem_mul
import Theorems.hex_88.hex_7d.Thm_GlobalTheory_VolPoly_IsSec_add
import Theorems.hex_f2.hex_bb.Thm_GlobalTheory_VolPoly_IsSec_mul
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_30.hex_34.Thm_GlobalTheory_ZH_AbelianPart_ab
import Theorems.hex_19.hex_14.Thm_GlobalTheory_ZH_FrameNorm_Reg_mul
import Theorems.hex_f5.hex_ff.Thm_GlobalTheory_ZH_PowSec_Reg_add
import Theorems.hex_cc.hex_8a.Thm_GlobalTheory_ZH_PowSec_Reg_mul
import Theorems.hex_09.hex_37.Thm_GlobalTheory_ZH_SecValue_ValM_add
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_1b.hex_31.Thm_GlobalTheory_ZH_TorusVal_NormIs_mul
import Theorems.hex_93.hex_88.Thm_GlobalTheory_ZH_TwSec_Cob_mul
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_63.hex_60.Thm_GlobalTheory_ZH_TwSec_IsProd_add
import Theorems.hex_ce.hex_59.Thm_GlobalTheory_ZJ_TestNorm_IsLift_centre
import Theorems.hex_2b.hex_a5.Thm_GlobalTheory_ZM_GenericDim_exists_common_field
import Theorems.hex_55.hex_06.Thm_GlobalTheory_ZM_GraphMor_exists_common_field
import Theorems.hex_5b.hex_42.Thm_GlobalTheory_ZM_IsGaloisCover_of_isPullback
import Theorems.hex_34.hex_13.Thm_GlobalTheory_isIntegral_pullback_of_smooth
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
set_option autoImplicit false
open GlobalTheory GlobalTheory.Desc GlobalTheory.Desc.GaussPt
namespace GlobalTheory.Desc.GaussPt
theorem _root_.solution : ∀ (σ : Setup) (x : Sp σ.R) (z : (σ.C x).G.left), Vert (σ.C x).G.hom (σ.ρ x σ.f) z → GaussAt (GlobalTheory.Desc.cst (σ.C x).G.hom) ((σ.C x).G.hom z).asIdeal (σ.θ x) (σ.W (spMap (σ.ρ x) ((σ.C x).G.hom z))) (regSet z) ∧ (σ.θ x) ⁻¹' (regSet z) = σ.W (spMap (σ.ρ x) ((σ.C x).G.hom z)) := by
  rintro σ x z ⟨hdim, hf⟩
  set q := (σ.C x).G.hom z with hq
  set p := spMap (σ.ρ x) q with hp
  have : q.asIdeal.IsPrime := q.2
  have := (σ.C x).semi.smooth
  have := (σ.C x).semi.geomConnected
  have := (σ.C p).semi.smooth
  have hcen : spMap (σ.ρ p) (closedPoint (σ.C p).R) = p := by
    rw [← σ.hρ]; exact (σ.C p).centre
  obtain ⟨Ω, _, u, u', hu, hu', huu⟩ :=
    exists_common_field (σ.ρ x) (σ.ρ p) q (closedPoint (σ.C p).R) hcen.symm
  obtain ⟨E, _, _, _, a, b, v, H, _, _, πa, πb, θa, θb, ha, hb, hab, hv, hva, hvb, hm, hH, ⟨hπa, -⟩,
    ⟨hπb, -⟩, hθa, hθb, hθ⟩ := GlobalTheory.T.abelianSchemeDescentData_charts_common σ x p Ω u u' hu' huu
  have := hH.smooth
  have := hH.geomConnected
  have hca : (maximalIdeal E).comap a = q.asIdeal := by
    rw [← hv, RingHom.comap_ker, hva, hu]
  have hcb : (maximalIdeal E).comap b = maximalIdeal _ := by
    rw [← hv, RingHom.comap_ker, hvb]; exact hu'
  have hf0 : σ.ρ x σ.f ≠ 0 := (map_ne_zero_iff _ (injective_of_flat (σ.flat x))).2 σ.hf
  have hf0' : σ.ρ p σ.f ≠ 0 := (map_ne_zero_iff _ (injective_of_flat (σ.flat p))).2 σ.hf
  have hq0 : q.asIdeal ≠ ⊥ := fun e => hf0 (by rwa [e] at hf)
  have hfE : a (σ.ρ x σ.f) ∈ maximalIdeal E := by rwa [← hca] at hf
  have hfE' : b (σ.ρ p σ.f) ∈ maximalIdeal E := by
    rwa [show b (σ.ρ p σ.f) = a (σ.ρ x σ.f) from (RingHom.congr_fun hab _).symm]
  have hfp : σ.ρ p σ.f ∈ maximalIdeal (σ.C p).R := by rw [← hcb]; exact hfE'
  have hz1 : Order.coheight z ≤ 1 := (coheight_le_one_iff z).2 hdim.le
  have : IsDiscreteValuationRing E := dvr_of_height
    (height_le_of_map a q.asIdeal (height_le_one q (coheight_le_one_of_flat _ z hz1)) hca (hu ▸ hm))
    fun e => (map_ne_zero_iff _ (injective_of_flat ha)).2 hf0 (by rwa [e] at hfE)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible E
  have hs := IsPullback.of_hasPullback H.hom (spMap (residue E))
  have : IsIntegral (pullback H.hom (spMap (residue E))) := isIntegral_pullback_of_smooth _ _
  set y := pullback.fst H.hom (spMap (residue E)) (genericPoint _) with hy
  have hyc : H.hom y = closedPoint E := (DvrModel.mem_range_special hs y).1 ⟨_, rfl⟩
  have hy1 : Order.coheight y ≤ 1 := by
    have := (DvrModel.isDiscreteValuationRing_stalk_generic hϖ hs).1
    exact (coheight_le_one_iff y).2 (IsDiscreteValuationRing.ringKrullDim_eq_one _).le
  have : Flat (spMap a) := (HasRingHomProperty.Spec_iff (P := @Flat)).2 ha
  have : Flat (spMap b) := (HasRingHomProperty.Spec_iff (P := @Flat)).2 hb
  have : Flat πa := MorphismProperty.of_isPullback hπa.flip inferInstance
  have : Flat πb := MorphismProperty.of_isPullback hπb.flip inferInstance
  have hya : (σ.C x).G.hom (πa y) = q := by
    rw [← Scheme.Hom.comp_apply, hπa.w, Scheme.Hom.comp_apply, hyc]
    exact PrimeSpectrum.ext hca
  have hyb : (σ.C p).G.hom (πb y) = closedPoint _ := by
    rw [← Scheme.Hom.comp_apply, hπb.w, Scheme.Hom.comp_apply, hyc]
    exact PrimeSpectrum.ext hcb
  have hyz : πa y = z := eq_of_coheight_le_one (σ.C x).G.hom hya (by rwa [hya])
    (coheight_le_one_of_flat _ y hy1) hz1
  have hz' := coheight_le_one_of_flat πb y hy1
  have hm0 : maximalIdeal (σ.C p).R ≠ ⊥ := fun e => hf0' (by rwa [e] at hfp)
  have hV : Vert (σ.C p).G.hom (σ.ρ p σ.f) (πb y) :=
    ⟨ringKrullDim_eq_one (σ.C p).G.hom (by rw [hyb]; exact hm0) hz', by rw [hyb]; exact hfp⟩
  have : IsDiscreteValuationRing (σ.C p).R := dvr_of_height
    (height_le_one (closedPoint (σ.C p).R : Sp (σ.C p).R)
      (hyb ▸ coheight_le_one_of_flat (σ.C p).G.hom _ hz')) hm0
  have hp1 : p.asIdeal.height = 1 := by
    have : Flat (spMap (σ.ρ x)) := (HasRingHomProperty.Spec_iff (P := @Flat)).2 (σ.flat x)
    have : p.asIdeal.IsPrime := p.2
    refine le_antisymm (height_le_one p (coheight_le_one_of_flat _ q (coheight_le_one_of_flat _ z hz1)))
      (Order.one_le_iff_ne_zero.2 fun e => σ.hf ?_)
    have h₁ : σ.f ∈ p.asIdeal := hf
    rwa [Ideal.height_eq_zero_iff_eq_bot.1 e] at h₁
  have g₁ := GlobalTheory.T.gauss_at_height_one_vertical_point σ p (πb y) hp1 hV
  have g₂ := gaussAt_pullback hπb hθb hs (σ.ρ p σ.f)
    ((map_ne_zero_iff _ (injective_of_flat hb)).2 hf0') hfE' hV.1.le
  have g₃ := GlobalTheory.Desc.GaussComp.gaussAt_comp _ E _ _ _ b _ _ (σ.θ p) θb (maximalIdeal _) (maximalIdeal E) (σ.W p)
    (regSet (πb y)) (regSet y) (injective_of_flat hb)
    (cst_injective (σ.C p).G.hom) (fun s hs h => hs (by rw [← hcb]; exact h))
    (comp_cst hθb (by rw [Category.id_comp]; exact hπb.w)) (linDisj_pullback hb (σ.C p).semi hπb hθb)
    (regAt_zero _) (fun u hu v hv => RegAt.add hu hv) (fun r u hu => (regAt_cst _ _ r).mul hu) g₁ g₂
  rw [← hθ] at g₃
  have ra : θa ⁻¹' regSet y = regSet z := by rw [preimage_regSet hθa, hyz]
  have rb := preimage_regSet hθb y
  constructor
  · have := σ.ab.proper
    exact GlobalTheory.Desc.GaussDown.gaussAt_descent σ.R _ E _ _ _ (σ.ρ x) a σ.c₀ _ _ (σ.θ x) θa q.asIdeal _ _ _ ha
      (cst_injective (σ.C x).G.hom)
      (fun s hs => notMem_maximalIdeal.1 fun h => hs (by rw [← hca]; exact h))
      (fun t ht => by rwa [← hca] at ht) (comp_cst (σ.hθ x) (σ.cart x).w)
      (comp_cst hθa (by rw [Category.id_comp]; exact hπa.w))
      (GlobalTheory.T.cartierSections_flat_baseChange_linearlyDisjoint σ.R _ (σ.ρ x) (σ.flat x) _ _ _ (σ.A.hom ≫ awayMap σ.f) (σ.C x).G.hom (σ.V x).ι (σ.φ x)
        (σ.θ x) inferInstance inferInstance (σ.cart x) (σ.hθ x) σ.D (σ.D₁ x) (σ.pull x)).1
      (linDisj_pullback ha (σ.C x).semi hπa hθa) ra g₃
  · rw [← ra, ← Set.preimage_comp, ← RingHom.coe_comp, hθ, RingHom.coe_comp, Set.preimage_comp, rb]
    ext w
    refine ⟨fun hw z' hz' => ?_, fun hw => hw _ hV⟩
    have hd : ∃ d : (σ.C p).R, d ≠ 0 ∧ GlobalTheory.Desc.cst (σ.C p).G.hom d * σ.θ p w ∈
        spanBy (GlobalTheory.Desc.cst (σ.C p).G.hom) (Set.range (σ.θ p)) :=
      ⟨1, one_ne_zero, spanBy_smul _ (subset_spanBy _ _ ⟨w, rfl⟩)⟩
    exact (GlobalTheory.T.gauss_at_height_one_vertical_point σ p z' hp1 hz' _ hd).2 ((g₁ _ hd).1 hw)
end GlobalTheory.Desc.GaussPt
