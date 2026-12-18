-- Prove2me | solution 1 for GlobalTheory.Port.jIn_nonempty_true
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T02:00:08.866399+00:00
-- url     : https://prove2.me/submissions/86d4fba0-8842-4260-9ebf-04e3397fe4f8

import Mathlib
import Definitions.hex_0f.hex_40.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ReadsMove
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_de.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_Joint0
import Definitions.hex_83.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JointCmpEmbeddingYAlt
import Definitions.hex_86.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TrueColumnChoiceGoodChartsEveryStageStatement
import Definitions.hex_1d.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TrueColumnOrthonormalCoordsEqGivenStatement
import Definitions.hex_b1.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CompanionLatticeTrueColumnBaseLatticeEqStandardStatement
import Definitions.hex_f9.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HServTwoSidesJoint0
import Definitions.hex_29.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TrueColumnTupleKernelsRationalStatement
import Definitions.hex_cd.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelCoefficientFieldLeCoefficientFieldStatement
import Definitions.hex_a4.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PlaceUnderTwistPrimeOverTupleRamifiedPrimeStatement
import Definitions.hex_d0.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnKernelDataCompatibleStepChartsStatement
import Definitions.hex_d4.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianChartComplexRationalIntegralForms
import Definitions.hex_ec.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointDeterminantEqNormOneClassOfLevel
import Definitions.hex_82.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemberLevelPrimeNotMemUnderLevelPrimes
import Definitions.hex_2e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevOkTwists
import Definitions.hex_9a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TrueColumnExistsChainChartsKernelDataForms
import Theorems.hex_ba.hex_f1.Thm_Formalism_BasicNotions_DGamMink_chTw
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_d3.hex_11.Thm_Formalism_HC_Der_exists_lift
import Theorems.hex_2c.hex_d8.Thm_Formalism_L2_Col_SameAt_refl
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_c7.hex_fe.Thm_Formalism_L2_Forms_ColsTiedSym_joint0
import Theorems.hex_21.hex_95.Thm_Formalism_L2_Forms_Joint_to0
import Theorems.hex_89.hex_e4.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_Test_herm
import Theorems.hex_12.hex_56.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_G0_herm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_ec.hex_13.Thm_Formalism_L2_Ker_exists_lift
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_9e.hex_1c.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_base
import Theorems.hex_5c.hex_4f.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_rep
import Theorems.hex_90.hex_db.Thm_Formalism_MainNotions_G_Joints_PlaneGramSpan_exists_lift
import Theorems.hex_a0.hex_52.Thm_Formalism_MainNotions_G_KAat_IsCG_pt
import Theorems.hex_84.hex_78.Thm_Formalism_MainNotions_J_exists_lift
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_34.hex_d5.Thm_Formalism_MainNotions_PlaneGram_TwistData_SameBlockAlt_refl
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_99.hex_56.Thm_Formalism_MainNotions_S_ThB_LocOk_to0
import Theorems.hex_9a.hex_7e.Thm_Formalism_MainNotions_S_ThB_StdHyp_to0
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_e1.hex_ff.Thm_GlobalTheory_AbelianImage_exists_lift
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_39.hex_49.Thm_GlobalTheory_AlgTower_exists_lift
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_1f.hex_70.Thm_GlobalTheory_CosetCrit_exists_lift
import Theorems.hex_98.hex_ea.Thm_GlobalTheory_CoupledLaw_exists_lift
import Theorems.hex_32.hex_77.Thm_GlobalTheory_CoverGlue_exists_lift
import Theorems.hex_36.hex_37.Thm_GlobalTheory_Degen_FormOnto_exists_lift
import Theorems.hex_34.hex_39.Thm_GlobalTheory_DenseBasis_exists_lift
import Theorems.hex_32.hex_1a.Thm_GlobalTheory_EX_Pt_Same_refl
import Theorems.hex_8e.hex_68.Thm_GlobalTheory_EndCalc_Rep_cmp
import Theorems.hex_20.hex_c1.Thm_GlobalTheory_Ex_ArcLift_exists_lift
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_61.hex_6c.Thm_GlobalTheory_Ex_QStr_exists_lift
import Theorems.hex_cb.hex_7d.Thm_GlobalTheory_Ex_RecPeriods_exists_lift
import Theorems.hex_00.hex_bd.Thm_GlobalTheory_Ex_StepInh_exists_lift
import Theorems.hex_7d.hex_6c.Thm_GlobalTheory_ExtLB_exists_lift
import Theorems.hex_06.hex_9b.Thm_GlobalTheory_FibreLinInd_exists_lift
import Theorems.hex_f4.hex_c1.Thm_GlobalTheory_FrameCmp_Bas_cmp
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_6d.hex_5e.Thm_GlobalTheory_FrameCmp_exists_lift
import Theorems.hex_df.hex_e6.Thm_GlobalTheory_FrameGen_Rel_refl
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_6f.hex_e9.Thm_GlobalTheory_FrameGen_exists_lift
import Theorems.hex_d1.hex_18.Thm_GlobalTheory_FramedBaseChange_refl
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_4c.hex_b3.Thm_GlobalTheory_Frames_ChartCover_exists_lift
import Theorems.hex_ae.hex_ff.Thm_GlobalTheory_Frames_Glue_exists_lift
import Theorems.hex_e1.hex_06.Thm_GlobalTheory_FullDescent_exists_lift
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_87.hex_3a.Thm_GlobalTheory_GenericExtend_exists_lift
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_ad.hex_ec.Thm_GlobalTheory_GenericHom_exists_lift
import Theorems.hex_95.hex_63.Thm_GlobalTheory_GenericPol_exists_lift
import Theorems.hex_e5.hex_34.Thm_GlobalTheory_GroupGlue_exists_lift
import Theorems.hex_66.hex_54.Thm_GlobalTheory_HasFields_exists_lift
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_27.hex_94.Thm_GlobalTheory_IsSymplecticBasis_exists_lift
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_4c.hex_ff.Thm_GlobalTheory_IsoDesc_exists_lift
import Theorems.hex_41.hex_24.Thm_GlobalTheory_IsomLift_exists_lift
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_ba.hex_3c.Thm_GlobalTheory_LN_ArcClause_exists_lift
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_92.hex_61.Thm_GlobalTheory_LocalQuad_HermClass_Congr_refl
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_7e.hex_6b.Thm_GlobalTheory_LvT_Shared_refl
import Theorems.hex_d7.hex_62.Thm_GlobalTheory_LvT_StartTie_exists_lift
import Theorems.hex_c3.hex_3f.Thm_GlobalTheory_LvT_ValEq_exists_lift
import Theorems.hex_d5.hex_e3.Thm_GlobalTheory_MatLaw_exists_lift
import Theorems.hex_00.hex_47.Thm_GlobalTheory_MemLoc_CrisMap_exists_lift
import Theorems.hex_84.hex_7b.Thm_GlobalTheory_MemLoc_SecEx_exists_lift
import Theorems.hex_1f.hex_dd.Thm_GlobalTheory_MemLoc_TateTwist_full
import Theorems.hex_1d.hex_46.Thm_GlobalTheory_Mem_Chr_AntiExist_exists_lift
import Theorems.hex_e9.hex_91.Thm_GlobalTheory_Mem_Col2_AdLift_exists_lift
import Theorems.hex_d0.hex_51.Thm_GlobalTheory_Mem_Col2_AdT_CongE_symm
import Theorems.hex_4f.hex_47.Thm_GlobalTheory_Mem_Col2_ChartLevel_exists_lift
import Theorems.hex_80.hex_93.Thm_GlobalTheory_Mem_Col2_FullDt_detPt_eq_u1Dt_of_level
import Theorems.hex_4f.hex_1d.Thm_GlobalTheory_Mem_Col2_FullDt_exists_lift
import Theorems.hex_4b.hex_7e.Thm_GlobalTheory_Mem_Col2_FullDt_normOneFiniteAdeleDetClass_of_isDetLift
import Theorems.hex_15.hex_41.Thm_GlobalTheory_Mem_Col2_IsSubLev_rat
import Theorems.hex_d3.hex_5a.Thm_GlobalTheory_Mem_Col2_TC_ChTw_Match_UnitaryLift_exists_lift
import Theorems.hex_36.hex_c9.Thm_GlobalTheory_Mem_Col2_TC_Chart0_lev0
import Theorems.hex_74.hex_b3.Thm_GlobalTheory_Mem_Col2_TC_ReadsKTop_readsK
import Theorems.hex_00.hex_7f.Thm_GlobalTheory_Mem_Col2_TC_val_tied
import Theorems.hex_3e.hex_0e.Thm_GlobalTheory_Mem_ColAd_Near_change
import Theorems.hex_19.hex_ab.Thm_GlobalTheory_Mem_DetClass_exists_lift
import Theorems.hex_b5.hex_df.Thm_GlobalTheory_Mem_LevTwist_T_notMem_under_uSG
import Theorems.hex_7a.hex_a3.Thm_GlobalTheory_Mem_LevTwist_levOk_twists
import Theorems.hex_cb.hex_58.Thm_GlobalTheory_Mem_TrueRecord_exists_lift
import Theorems.hex_5b.hex_8d.Thm_GlobalTheory_Mem_ZeroGrp_exists_lift
import Theorems.hex_15.hex_45.Thm_GlobalTheory_Member_Arch_exists_lift
import Theorems.hex_2d.hex_dd.Thm_GlobalTheory_Models_Cpt_Above_exists_lift
import Theorems.hex_12.hex_24.Thm_GlobalTheory_OneBasis_Calc_exists_lift
import Theorems.hex_57.hex_25.Thm_GlobalTheory_OneBasis_Places_exists_lift
import Theorems.hex_53.hex_30.Thm_GlobalTheory_PointDescent_exists_lift
import Theorems.hex_a9.hex_21.Thm_GlobalTheory_PointQuot_exists_lift
import Theorems.hex_ba.hex_90.Thm_GlobalTheory_PolFibre_refl
import Theorems.hex_15.hex_de.Thm_GlobalTheory_PtTie_PtTieF_base
import Theorems.hex_56.hex_45.Thm_GlobalTheory_PtTie_SecTieF_base
import Theorems.hex_65.hex_4f.Thm_GlobalTheory_PushInv_exists_lift
import Theorems.hex_4f.hex_b9.Thm_GlobalTheory_QuasiAffineTorus_exists_lift
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_80.hex_3a.Thm_GlobalTheory_RelExp_exists_lift
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_d8.hex_a7.Thm_GlobalTheory_SS_ArcInf_TwoVar_rel
import Theorems.hex_a2.hex_af.Thm_GlobalTheory_SS_ArcInf_exists_lift
import Theorems.hex_67.hex_44.Thm_GlobalTheory_SS_Dil_exists_lift
import Theorems.hex_c4.hex_a8.Thm_GlobalTheory_SS_OrdProd_exists_lift
import Theorems.hex_c9.hex_04.Thm_GlobalTheory_SS_PowLocus_exists_lift
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_fb.hex_dc.Thm_GlobalTheory_SS_Smoothening_exists_lift
import Theorems.hex_bd.hex_91.Thm_GlobalTheory_SS_Weight_exists_lift
import Theorems.hex_c8.hex_11.Thm_GlobalTheory_SecAff_exists_lift
import Theorems.hex_2c.hex_76.Thm_GlobalTheory_SecLiftClosed_exists_lift
import Theorems.hex_4f.hex_b2.Thm_GlobalTheory_SecLift_exists_lift
import Theorems.hex_cc.hex_f8.Thm_GlobalTheory_SecLimit_exists_lift
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_f9.hex_55.Thm_GlobalTheory_SemiAbelianDescent_exists_lift
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_95.Thm_GlobalTheory_SerreLemma_exists_lift
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_7f.hex_e1.Thm_GlobalTheory_ShFam_SrcFam_pins
import Theorems.hex_63.hex_c0.Thm_GlobalTheory_SharpPull_exists_lift
import Theorems.hex_1c.hex_e2.Thm_GlobalTheory_SmallExtLift_exists_lift
import Theorems.hex_91.hex_6c.Thm_GlobalTheory_SmoothDescent_exists_lift
import Theorems.hex_8f.hex_32.Thm_GlobalTheory_SpecialTorsion_exists_lift
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_b3.hex_95.Thm_GlobalTheory_Specialise_exists_lift
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_38.hex_3a.Thm_GlobalTheory_TUniq_exists_lift
import Theorems.hex_8d.hex_aa.Thm_GlobalTheory_T_companionLattice_trueColumn_baseLattice_eq_standard
import Theorems.hex_a5.hex_69.Thm_GlobalTheory_T_kernelCoefficientField_le_coefficientField
import Theorems.hex_e7.hex_31.Thm_GlobalTheory_T_placeUnderTwistPrime_over_tupleRamifiedPrime
import Theorems.hex_27.hex_0e.Thm_GlobalTheory_T_trueColumnChoice_goodCharts_every_stage
import Theorems.hex_a6.hex_1c.Thm_GlobalTheory_T_trueColumnTupleKernels_rational
import Theorems.hex_ad.hex_d2.Thm_GlobalTheory_T_trueColumn_kernelData_compatible_stepCharts
import Theorems.hex_ec.hex_0a.Thm_GlobalTheory_T_trueColumn_orthonormalCoords_eq_given
import Theorems.hex_0a.hex_be.Thm_GlobalTheory_TestLat_WeylLocal_exists_lift
import Theorems.hex_ba.hex_44.Thm_GlobalTheory_ThetaMove_Dom_refl
import Theorems.hex_03.hex_fd.Thm_GlobalTheory_ThetaMove_Dom_trans
import Theorems.hex_bd.hex_a7.Thm_GlobalTheory_ThetaMove_PeriodComp_full
import Theorems.hex_8e.hex_7d.Thm_GlobalTheory_Toroidal_IsToricChart_forms
import Theorems.hex_bc.hex_9d.Thm_GlobalTheory_TorsionGenus_exists_lift
import Theorems.hex_08.hex_be.Thm_GlobalTheory_TorsionTranslate_exists_lift
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_16.hex_b8.Thm_GlobalTheory_TorusExt_exists_lift
import Theorems.hex_ea.hex_02.Thm_GlobalTheory_TorusLift_exists_lift
import Theorems.hex_d1.hex_a1.Thm_GlobalTheory_TorusQuotientLift_Graded_exists_lift
import Theorems.hex_a7.hex_93.Thm_GlobalTheory_TripleGlue_exists_lift
import Theorems.hex_f8.hex_33.Thm_GlobalTheory_TwU_AtTrue_ReadsOne_readsK
import Theorems.hex_81.hex_8e.Thm_GlobalTheory_TwoLattices_exists_lift
import Theorems.hex_7b.hex_64.Thm_GlobalTheory_UT_CoefVal_HV_cmp
import Theorems.hex_79.hex_61.Thm_GlobalTheory_UU_BiLift_exists_lift
import Theorems.hex_61.hex_cb.Thm_GlobalTheory_UU_PullB_refl
import Theorems.hex_79.hex_0e.Thm_GlobalTheory_UU_TQ_exists_lift
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_cd.hex_20.Thm_GlobalTheory_UU_TowerEx_exists_lift
import Theorems.hex_de.hex_fd.Thm_GlobalTheory_Unif_PolyStep_exists_lift
import Theorems.hex_88.hex_b1.Thm_GlobalTheory_ZH_ClosLift_exists_lift
import Theorems.hex_0b.hex_10.Thm_GlobalTheory_ZH_ClosureLifting_exists_lift
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_2e.hex_af.Thm_GlobalTheory_ZH_SecCoord_exists_lift
import Theorems.hex_86.hex_80.Thm_GlobalTheory_ZH_TorsionValue_exists_lift
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_1a.hex_f9.Thm_GlobalTheory_ZJ_TestNorm_IsLift_base
import Theorems.hex_74.hex_6a.Thm_GlobalTheory_ZJ_TestNorm_exists_lift
import Theorems.hex_30.hex_56.Thm_GlobalTheory_ZM_TMap_refl
import Theorems.hex_10.hex_9f.Thm_GlobalTheory_hServTwoSidesJoint0
import Theorems.hex_a6.hex_8a.Thm_PI_TwNormLat_W_herm
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_f1.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWO_exists_lift
import Theorems.hex_7f.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tie
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_96.hex_4a.Thm_ReciprocityTheory_L2DbarEstimates_I_tw
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_b7.hex_28.Thm_ReciprocityTheory_L2DbarEstimates_tw


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix GlobalTheory.TwU GlobalTheory.TwU.AtTrue
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 4000000
namespace GlobalTheory.Port
theorem _root_.solution : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → TC.Pins B X → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)) (l0 : I.Law0 l) (L : SizeData₂ (I.rec7 l Z)) (hT : GatTies (I.rec7 l Z)) (Gi : G.Inst (I.rec7 l Z) L) (Gl : G.LatInst (I.rec7 l Z)) (K : G.Consts) (Y : DivX (I.rec7 l Z)) (cX : ExtraC) (ex : Extra (I.rec7 l Z) L hT Gi Gl K Y cX) (t : KerEntTied ex) (C : ColsTiedSym (I.rec7 l Z)) (full : ColsFullS C) (g : Formalism.L2.G.GroupCompatibilityAll (I.rec7 l Z) hT ex.cmp), I.IsTw → ColIn.JetsIn I → ex.tw = I.tw l l0 Z → ex.errX.piT = X.piT → I.StdKer l Z t → GlobalTheory.Pdv.StdRd I l Z t → (∀ (u : B.Word) (a : I.ι) (i : ℕ) (c : ((I.rec7 l Z).chTw u a).cls i), (t.rd u a).pin i c ↔ (i + 1 ≤ B.R.m ∨ ∃ d, OverRow (Pr := B.primes X) (R := B.R) I.sel (I.tup a) u d ((I.stp u a i).rep c).1.1)) → I.StdC l Z C → I.StdDt l Z full.1.base.dt → g.herm = full.1.to0 → (g.forms = fun u => (C.forms u).to0) → (∀ z : (I.rec7 l Z).Dt, ∃ r : (I.rec7 l Z).what₂.LL, (I.rec7 l Z).what₂.embLL r = (((I.rec7 l Z).chiD z : ℂˣ) : ℂ)) → ∀ (u : B.Word) (a : I.ι), Nonempty (GlobalTheory.Port.JIn t u a) := by
  intro B X I hI hP l Z l0 L hT Gi Gl K Y cX ex t C full g hTw hJets hex hpi hSK hRd hpin hSC hDt hherm hforms hchiD u a
  classical
  let Q : Finset (HeightOneSpectrum (𝓞 (I.rec7 l Z).host.F)) := (I.Q a).image (fun P => P.under (𝓞 B.host.F))
  have hQ : ∀ v, v ∈ Q ↔ I.UnderQ a v := by
    intro v
    exact Finset.mem_image
  obtain ⟨Ch, chOf, eY, Kc, hK, hCh0, hlev0, hy0⟩ := GlobalTheory.T.trueColumnChoice_goodCharts_every_stage I hI hP l Z u (C.forms u) a Q hQ (hSC u)
  have hbad : ∀ v ∈ badQ (I.rec7 l Z) Q, v ∈ badG (I.rec7 l Z) ∨ I.UnderQ a v := by
    intro v hv
    rcases hv with hv | hv
    · exact Or.inl hv
    · exact Or.inr ((hQ v).1 hv)
  obtain ⟨A, hpins, htie⟩ := GlobalTheory.T.trueColumn_kernelData_compatible_stepCharts I hI hP l Z L hT Gi Gl K Y cX ex t u a (badQ (I.rec7 l Z) Q) Ch chOf eY Kc
    full.1.base.dt hTw hSK hRd hpin hpi hDt hbad
    (fun i hi => ⟨(hK i hi).2.2.1.readsK, (hK i hi).2.1⟩) (fun i hi β => ((hK i hi).2.2.2 β).1)
    (fun i hi β => by
      obtain ⟨n, hn, h⟩ := ((hK i hi).2.2.2 β).2
      exact ⟨n, hn, fun κ _ => h κ⟩) (fun _ i hi c y hy => by
    obtain ⟨k, hR, hk1⟩ := (hK i hi).2.2.1
    obtain ⟨p, hp, hN⟩ := hR.k_std (chOf i hi c)
    have e := GlobalTheory.Mem.Col2.FullDt.detPt_eq_u1Dt_of_level B.R B.host _ _ _ _ I.SQ _ _ (k (chOf i hi c)) y
      (GlobalTheory.Mem.LevTwist.levOk_twists B X I hI).1 (hR.pt c) hp.uni (hN ▸ hp.lat)
      (fun P hP => hk1 _ _ (GlobalTheory.Mem.LevTwist.T_notMem_under_uSG B X I hI u P hP)) hy
    obtain ⟨b, hb⟩ := GlobalTheory.Mem.Col2.FullDt.exists_lift B.host y
    rw [e, GlobalTheory.Mem.Col2.FullDt.normOneFiniteAdeleDetClass_of_isDetLift B.host I.SQ y b hb, hDt y b hb])
  have hf : g.forms u = (C.forms u).to0 := congrFun hforms u
  refine ⟨{
      Gd := g
      Hh := full.1.base
      rel := full.1.relDet
      St := charts I l Z u a (badQ (I.rec7 l Z) Q) Ch chOf eY Kc
      A := A
      a := B.fields.conjO (X.piT u)
      pins := hpins
      tie := htie
      val := ?val
      fin := fun i hi => (hK i hi).1
      ord := fun i hi β => ((hK i hi).2.2.2 β).2
      base := ?base
      joint0 := GlobalTheory.hServTwoSidesJoint0 hT ex.cmp g C full hherm hforms u
      e0 := I.eCls0 l u a
      jointCmpEmbeddingY := Equiv.refl _
      e0Tw := ?e0Tw
      lev0 := ?lev0
      ch0 := hCh0
      y0 := ?y0
      fr0 := ?fr0
      rat := fun j hj => GlobalTheory.T.trueColumnTupleKernels_rational I hI hP l Z l0 ex.tw hJets hex u a j hj
      kin := GlobalTheory.T.kernelCoefficientField_le_coefficientField I hI hP l Z L hT Gi Gl K Y cX ex t hSK
      chiD := hchiD }⟩
  case val =>
    intro i hi
    rw [hex]
    exact GlobalTheory.Mem.Col2.TC.val_tied I hI hP l Z u a i hi _ (Ch i hi) (chOf i hi) (Kc i hi) (eY i hi)
      (hK i hi).2.2.1.readsK (hK i hi).2.1
  case base =>
    intro i hi β
    obtain ⟨k, hR, _⟩ := (hK i hi).2.2.1
    rw [GlobalTheory.T.trueColumn_orthonormalCoords_eq_given I hI hP l Z L hT Gi Gl K Y cX ex t u a _ Ch chOf eY Kc full.1.base.dt A hSK (fun i hi => (hK i hi).2.1) hpins i hi]
    exact GlobalTheory.T.companionLattice_trueColumn_baseLattice_eq_standard I hI hP l Z u i hi _ (fun x => hR.lb β x)
  case e0Tw =>
    intro φ c y
    change φ ((I.eCls0 l u a).symm (I.eCls0 l u a c)) y = φ c y
    exact congrFun (congrArg φ ((I.eCls0 l u a).symm_apply_apply c)) y
  case lev0 =>
    rw [hf]
    exact hlev0
  case y0 =>
    rw [hf]
    intro c
    obtain ⟨κ, h1, h2, h3⟩ := hy0 c
    refine ⟨κ, h1, h2, fun v hv => h3 v fun hvQ => ?_⟩
    obtain ⟨q, hq, hqv⟩ := GlobalTheory.T.placeUnderTwistPrime_over_tupleRamifiedPrime I hI hP l Z L hT Gi Gl K Y cX ex t hSK a v ((hQ v).1 hvQ)
    exact hv q hq hqv
  case fr0 =>
    rw [hf]
    intro y
    apply Subtype.ext
    exact ((hK 0 (Nat.zero_le _)).2.1 y).trans ((hSC u).eY 0 (Nat.zero_le _) (Or.inl rfl) y).symm
end GlobalTheory.Port
