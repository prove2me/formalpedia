-- Prove2me | solution 1 for GlobalTheory.TorRef.extendSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-09T20:41:02.012727+00:00
-- url     : https://prove2.me/submissions/ce13f53c-694f-45da-96ef-0cdf42f80f52

import Mathlib
import Definitions.hex_43.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HomExtNormalSt
import Definitions.hex_92.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ArcGenericPointExtendsPowerSeries
import Definitions.hex_b1.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SectionFramesMoveToCoverAndRingExtension
import Definitions.hex_cc.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGenOfFrames
import Definitions.hex_74.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenericSectionExtendsNormal
import Definitions.hex_fb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSpecMapFromSpecOfRangeSubset
import Definitions.hex_95.hex_73.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SemiAbelianModelDeterminedByGenericFibre
import Definitions.hex_07.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PulledSectionsFormBasisIdOfPulledSectionsFormBas
import Definitions.hex_13.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFiniteEtaleSurjective
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_13.hex_47.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsoUniqueOfRig
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_2b.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFrameOfFreeSec
import Theorems.hex_79.hex_ba.Thm_GlobalTheory_TorRef_exists_sabPull
import Theorems.hex_d9.hex_97.Thm_GlobalTheory_TorRef_exists_frame_of_freeSec
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_e1.hex_ff.Thm_GlobalTheory_AbelianImage_exists_lift
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_39.hex_49.Thm_GlobalTheory_AlgTower_exists_lift
import Theorems.hex_35.hex_33.Thm_GlobalTheory_CentredPlace_exists_extension
import Theorems.hex_98.hex_3c.Thm_GlobalTheory_ClosedPol_spMap_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_2f.hex_17.Thm_GlobalTheory_ConjPermutes_spMap_comp
import Theorems.hex_1f.hex_70.Thm_GlobalTheory_CosetCrit_exists_lift
import Theorems.hex_32.hex_77.Thm_GlobalTheory_CoverGlue_exists_lift
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_36.hex_37.Thm_GlobalTheory_Degen_FormOnto_exists_lift
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_34.hex_39.Thm_GlobalTheory_DenseBasis_exists_lift
import Theorems.hex_20.hex_c1.Thm_GlobalTheory_Ex_ArcLift_exists_lift
import Theorems.hex_61.hex_6c.Thm_GlobalTheory_Ex_QStr_exists_lift
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_cb.hex_7d.Thm_GlobalTheory_Ex_RecPeriods_exists_lift
import Theorems.hex_00.hex_bd.Thm_GlobalTheory_Ex_StepInh_exists_lift
import Theorems.hex_d2.hex_a6.Thm_GlobalTheory_Ex_UnifModel_spMap_comp
import Theorems.hex_48.hex_a4.Thm_GlobalTheory_ExtLB_exists_extension
import Theorems.hex_7d.hex_6c.Thm_GlobalTheory_ExtLB_exists_lift
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_2d.hex_73.Thm_GlobalTheory_FamSiegel_exists_extension
import Theorems.hex_e2.hex_81.Thm_GlobalTheory_FamSiegel_proper
import Theorems.hex_8d.hex_b6.Thm_GlobalTheory_FamilyModel_spMap_comp
import Theorems.hex_06.hex_9b.Thm_GlobalTheory_FibreLinInd_exists_lift
import Theorems.hex_1e.hex_20.Thm_GlobalTheory_FieldModel_spMap_comp
import Theorems.hex_f0.hex_d0.Thm_GlobalTheory_FinEt_IsSplitOfRank_of_isPullback
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_54.hex_20.Thm_GlobalTheory_FrameBasis_IsBas_card_eq
import Theorems.hex_b1.hex_2b.Thm_GlobalTheory_FrameCmp_Cmp_card_eq
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_72.hex_10.Thm_GlobalTheory_FrameCmp_GeoCmp_card_eq
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_6d.hex_5e.Thm_GlobalTheory_FrameCmp_exists_lift
import Theorems.hex_f2.hex_7c.Thm_GlobalTheory_FrameCmp_spMap_comp
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_b8.hex_c4.Thm_GlobalTheory_FrameGen_card_eq
import Theorems.hex_82.hex_0d.Thm_GlobalTheory_FrameGen_exists_chart_local
import Theorems.hex_2f.hex_6f.Thm_GlobalTheory_FrameGen_exists_gen_of_frames
import Theorems.hex_6f.hex_e9.Thm_GlobalTheory_FrameGen_exists_lift
import Theorems.hex_d5.hex_c4.Thm_GlobalTheory_FramePull_frame_pull
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_4c.hex_b3.Thm_GlobalTheory_Frames_ChartCover_exists_lift
import Theorems.hex_ae.hex_ff.Thm_GlobalTheory_Frames_Glue_exists_lift
import Theorems.hex_e1.hex_06.Thm_GlobalTheory_FullDescent_exists_lift
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_4a.hex_59.Thm_GlobalTheory_GenericExt_exists_extension
import Theorems.hex_87.hex_3a.Thm_GlobalTheory_GenericExtend_exists_lift
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_ad.hex_ec.Thm_GlobalTheory_GenericHom_exists_lift
import Theorems.hex_95.hex_63.Thm_GlobalTheory_GenericPol_exists_lift
import Theorems.hex_1f.hex_99.Thm_GlobalTheory_GenericSpread_spMap_comp
import Theorems.hex_e5.hex_34.Thm_GlobalTheory_GroupGlue_exists_lift
import Theorems.hex_66.hex_54.Thm_GlobalTheory_HasFields_exists_lift
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_89.hex_55.Thm_GlobalTheory_HomIntegral_exists_extension
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_f8.hex_ff.Thm_GlobalTheory_IsAffineQuotient_of_isPullback
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_27.hex_94.Thm_GlobalTheory_IsSymplecticBasis_exists_lift
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_4c.hex_ff.Thm_GlobalTheory_IsoDesc_exists_lift
import Theorems.hex_71.hex_a4.Thm_GlobalTheory_KS_KerZero_spMap_comp
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_ba.hex_3c.Thm_GlobalTheory_LN_ArcClause_exists_lift
import Theorems.hex_b9.hex_71.Thm_GlobalTheory_LN_ArcExtends_exists_extension
import Theorems.hex_53.hex_c7.Thm_GlobalTheory_LN_ArcExtends_exists_lift_finite
import Theorems.hex_69.hex_4a.Thm_GlobalTheory_LN_ArcExtends_exists_normalisation
import Theorems.hex_5e.hex_3d.Thm_GlobalTheory_LN_ArcExtends_polAt_moduli
import Theorems.hex_c2.hex_62.Thm_GlobalTheory_LN_ArcExtends_spMap_jK
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_e4.hex_9b.Thm_GlobalTheory_LevelCover_sab_cancel
import Theorems.hex_13.hex_2c.Thm_GlobalTheory_LevelCover_sab_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_61.hex_1a.Thm_GlobalTheory_LevelTheta_spMap_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_11.hex_8c.Thm_GlobalTheory_ModFam_exists_sabPull
import Theorems.hex_2d.hex_dd.Thm_GlobalTheory_Models_Cpt_Above_exists_lift
import Theorems.hex_12.hex_74.Thm_GlobalTheory_NeutralLevel_exists_extension
import Theorems.hex_c3.hex_1b.Thm_GlobalTheory_NormalCubeExt_exists_extension
import Theorems.hex_12.hex_24.Thm_GlobalTheory_OneBasis_Calc_exists_lift
import Theorems.hex_57.hex_25.Thm_GlobalTheory_OneBasis_Places_exists_lift
import Theorems.hex_43.hex_80.Thm_GlobalTheory_PelTangent_spMap_comp
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_53.hex_30.Thm_GlobalTheory_PointDescent_exists_lift
import Theorems.hex_a9.hex_21.Thm_GlobalTheory_PointQuot_exists_lift
import Theorems.hex_58.hex_40.Thm_GlobalTheory_PolSpread_spMap_comp
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_09.hex_31.Thm_GlobalTheory_PowerExtensionEvaluation_exists_extension
import Theorems.hex_70.hex_e3.Thm_GlobalTheory_PrimSec_exists_extension
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_65.hex_4f.Thm_GlobalTheory_PushInv_exists_lift
import Theorems.hex_4f.hex_b9.Thm_GlobalTheory_QuasiAffineTorus_exists_lift
import Theorems.hex_2b.hex_c3.Thm_GlobalTheory_RatPointConn_of_isPullback
import Theorems.hex_c5.hex_c6.Thm_GlobalTheory_RedPts_spMap_comp
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_80.hex_3a.Thm_GlobalTheory_RelExp_exists_lift
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_3a.hex_f3.Thm_GlobalTheory_ResultantNorm_card_eq
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_77.hex_02.Thm_GlobalTheory_SS_AmpCub_ample
import Theorems.hex_8e.hex_a3.Thm_GlobalTheory_SS_AmpSub_exists_chart_local
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_a2.hex_af.Thm_GlobalTheory_SS_ArcInf_exists_lift
import Theorems.hex_67.hex_44.Thm_GlobalTheory_SS_Dil_exists_lift
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_c4.hex_a8.Thm_GlobalTheory_SS_OrdProd_exists_lift
import Theorems.hex_c9.hex_04.Thm_GlobalTheory_SS_PowLocus_exists_lift
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_fb.hex_dc.Thm_GlobalTheory_SS_Smoothening_exists_lift
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_bd.hex_91.Thm_GlobalTheory_SS_Weight_exists_lift
import Theorems.hex_c8.hex_11.Thm_GlobalTheory_SecAff_exists_lift
import Theorems.hex_2c.hex_76.Thm_GlobalTheory_SecLiftClosed_exists_lift
import Theorems.hex_4f.hex_b2.Thm_GlobalTheory_SecLift_exists_lift
import Theorems.hex_cc.hex_f8.Thm_GlobalTheory_SecLimit_exists_lift
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_f9.hex_55.Thm_GlobalTheory_SemiAbelianDescent_exists_lift
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_95.Thm_GlobalTheory_SerreLemma_exists_lift
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_63.hex_c0.Thm_GlobalTheory_SharpPull_exists_lift
import Theorems.hex_1c.hex_e2.Thm_GlobalTheory_SmallExtLift_exists_lift
import Theorems.hex_91.hex_6c.Thm_GlobalTheory_SmoothDescent_exists_lift
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_8f.hex_32.Thm_GlobalTheory_SpecialTorsion_exists_lift
import Theorems.hex_fe.hex_2f.Thm_GlobalTheory_Specialise_HasCoords_spMap_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_a2.hex_5d.Thm_GlobalTheory_Specialise_Specializes_of_isPullback
import Theorems.hex_c5.hex_cd.Thm_GlobalTheory_Specialise_exists_extension
import Theorems.hex_b3.hex_95.Thm_GlobalTheory_Specialise_exists_lift
import Theorems.hex_15.hex_8d.Thm_GlobalTheory_SplitReduction_spMap_comp
import Theorems.hex_d9.hex_68.Thm_GlobalTheory_SpreadLevel_exists_extension
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_38.hex_3a.Thm_GlobalTheory_TUniq_exists_lift
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_86.hex_a9.Thm_GlobalTheory_ThetaCrit_spMap_comp
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_89.hex_47.Thm_GlobalTheory_ThetaTranslate_exists_normalisation
import Theorems.hex_07.hex_89.Thm_GlobalTheory_TopOfFamily_spMap_comp
import Theorems.hex_bc.hex_9d.Thm_GlobalTheory_TorsionGenus_exists_lift
import Theorems.hex_08.hex_be.Thm_GlobalTheory_TorsionTranslate_exists_lift
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_27.hex_fd.Thm_GlobalTheory_TorusConst_exists_extension
import Theorems.hex_db.hex_f6.Thm_GlobalTheory_TorusExtBaseChange_exists_extension
import Theorems.hex_16.hex_b8.Thm_GlobalTheory_TorusExt_exists_lift
import Theorems.hex_ea.hex_02.Thm_GlobalTheory_TorusLift_exists_lift
import Theorems.hex_d1.hex_a1.Thm_GlobalTheory_TorusQuotientLift_Graded_exists_lift
import Theorems.hex_a7.hex_93.Thm_GlobalTheory_TripleGlue_exists_lift
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_79.hex_61.Thm_GlobalTheory_UU_BiLift_exists_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_79.hex_0e.Thm_GlobalTheory_UU_TQ_exists_lift
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_cd.hex_20.Thm_GlobalTheory_UU_TowerEx_exists_lift
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_de.hex_fd.Thm_GlobalTheory_Unif_PolyStep_exists_lift
import Theorems.hex_91.hex_03.Thm_GlobalTheory_VeryAmplePow_ample
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_88.hex_b1.Thm_GlobalTheory_ZH_ClosLift_exists_lift
import Theorems.hex_0b.hex_10.Thm_GlobalTheory_ZH_ClosureLifting_exists_lift
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_2e.hex_af.Thm_GlobalTheory_ZH_SecCoord_exists_lift
import Theorems.hex_6a.hex_ae.Thm_GlobalTheory_ZH_TestMap_spMap_comp
import Theorems.hex_86.hex_80.Thm_GlobalTheory_ZH_TorsionValue_exists_lift
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_74.hex_6a.Thm_GlobalTheory_ZJ_TestNorm_exists_lift
import Theorems.hex_57.hex_c1.Thm_GlobalTheory_ZM_CoordChart_spMap_comp
import Theorems.hex_18.hex_5c.Thm_GlobalTheory_ZM_GenericDim_exists_extension
import Theorems.hex_d6.hex_b9.Thm_GlobalTheory_ZM_GenericTrdeg_spMap_comp
import Theorems.hex_5b.hex_42.Thm_GlobalTheory_ZM_IsGaloisCover_of_isPullback
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_1c.hex_fc.Thm_GlobalTheory_ZM_NearBuild_spMap_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_7f.hex_e8.Thm_GlobalTheory_ZM_UnivProp_spMap_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_f9.hex_1e.Thm_GlobalTheory_allSixLaws
import Theorems.hex_30.hex_54.Thm_GlobalTheory_extension_descends_of_isIntegral
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_f1.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWO_exists_lift
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_51.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_abLocusOne
import Theorems.hex_ca.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_abLocus_pullback
import Theorems.hex_28.hex_40.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_projProper
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
import Theorems.hex_58.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_exists
import Theorems.hex_d7.hex_fb.Thm_ReciprocityTheory_GeometryOfNumbersTheory_IsFrame_card_eq
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open MonoidalCategory CartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam
open scoped CategoryTheory.Obj Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TorRef
namespace GlobalTheory.TorRef
theorem _root_.solution : ExtendSt := by
  intro E _ _ _ H D l Xo c O O' _ _ β β' C Y R _ _ _ ξ t mt y b m hR hy hs ⟨Z, π, tZ, mZ, hfin, hsurj, ⟨Am⟩⟩ h1 hm
  obtain ⟨hL, hL₂, -⟩ := GlobalTheory.allSixLaws
  obtain ⟨_, _, hc, _⟩ := hR
  have := hfin
  have := hsurj
  obtain ⟨u, ⟨n₀⟩⟩ := exists_sabPull y C.oF.t
  obtain ⟨aC, -⟩ := LevelCover.sab_comp n₀ C.m (e := y ≫ C.j) rfl
  obtain ⟨n₁, -⟩ := LevelCover.sab_comp n₀ C.m0.toSABMap rfl
  obtain ⟨n₂, -⟩ := LevelCover.sab_cancel Y.m0.toSABMap n₁ y rfl
  obtain ⟨n₃, -⟩ := LevelCover.sab_comp n₂ Y.m (e := y ≫ Y.j) rfl
  obtain ⟨aT, -⟩ := LevelCover.sab_cancel mt n₃ (jK R) hy.symm
  have hu : IsProper u.G.hom := MorphismProperty.of_isPullback (P := @IsProper) n₀.cart.1 C.oF.proper
  obtain ⟨k₁, f₁, hf₁⟩ := exists_frame_of_freeSec hL.globalFns t C.t u (y ≫ C.j) hu aT aC 1 h1
  obtain ⟨n, f₂, hf₂⟩ := exists_frame_of_freeSec hL.globalFns t C.t u (y ≫ C.j) hu aT aC (m ^ 2) hm
  let g : R →+* R := RingHom.id R
  let gam : FractionRing R →+* FractionRing R := RingHom.id _
  have hgam : ∀ r, gam (algebraMap R _ r) = algebraMap R _ (g r) := fun _ => rfl
  obtain ⟨L, _, σ, z, hσ, hz⟩ := ArcExtends.exists_lift_finite π (y ≫ C.j)
  obtain ⟨R₂, _, _, _, _, _, hch, g₂, f, hf, hint⟩ :=
    ArcExtends.exists_normalisation R hc hgam (RingHom.Finite.id R) hσ
  have hx : (spMap f ≫ z) ≫ π = spMap (f.comp σ) ≫ y ≫ C.j := by
    rw [Category.assoc, hz, spMap_comp, Category.assoc]
  have hP := ArcExtends.polAt_moduli C y
  obtain ⟨θ, hθ, bθ⟩ := FramePull.frame_pull hL hL₂ E H _ Z C.t tZ π mZ R R₂ g₂ _ hf _ _ hx hP 1 k₁ _ hf₁
  obtain ⟨ff, hff, bff⟩ := FramePull.frame_pull hL hL₂ E H _ Z C.t tZ π mZ R R₂ g₂ _ hf _ _ hx hP (m ^ 2) n _ hf₂
  have hab : Set.range (spMap f ≫ z) ⊆ abLocus tZ.G := by
    rintro _ ⟨p, rfl⟩
    refine (abLocus_pullback abLocusOne C.t.semi mZ.cart.1 _).1 (abLocusOne _ C.t.G C.t.semi _ _ hP.1 ?_)
    exact ⟨spMap (f.comp σ) p, (congrArg (fun q => q p) hx).symm⟩
  have tθ : ∀ i, FrameGen.TraitBasis tZ.G tZ.PP.L 1 (Am.A.U i) (fun _ : Fin 1 => Am.th i) :=
    fun i W _ _ _ hW χ h => (Am.trait i W hW χ h).1
  obtain ⟨i₀, hi₀⟩ := FrameGen.exists_chart_local Am.isLB (spMap f ≫ z)
  obtain ⟨xi⟩ := FrameGen.exists_lift (spMap f ≫ z) _ hi₀
  obtain rfl : k₁ = 1 := FrameGen.card_eq tZ.PP.isLB (tθ i₀) hab hθ bθ xi
  obtain ⟨θ', rfl⟩ : ∃ θ', θ = fun _ : Fin 1 => θ' := ⟨θ 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
  obtain ⟨e, he, hE⟩ := FrameGen.exists_gen_of_frames Z tZ.G tZ.PP.L tZ.PP.isLB (m ^ 2) Am Am.A rfl R₂ _ hab θ' n ff hθ hff bθ bff hch
  have := projProper _ _ _ C.proj
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace (π ≫ C.s)
  have : QuasiSeparatedSpace Z := quasiSeparatedSpace_of_quasiSeparated (π ≫ C.s)
  have hG : ∀ r, ((f.comp σ).comp gam) (algebraMap R _ r) = algebraMap R₂ _ ((g₂.comp g) r) := fun r =>
    (congrArg (f.comp σ) (hgam r)).trans (hf _)
  have hx' : (spMap f ≫ z) ≫ π = spMap ((f.comp σ).comp gam) ≫ y ≫ C.j := hx
  obtain ⟨χ₂, hχ₂⟩ := ExtLB.exists_extension Z Am.A Am.isLB Am.ample R₂ _ e he fun V _ _ _ hV φ gV hgV => by
    have := hV.1
    obtain ⟨χ, hχ, -⟩ := val_exists (π ≫ C.s) (spMap gV ≫ spMap f ≫ z)
      (spMap φ ≫ spMap (g₂.comp g) ≫ spMap b) (by
        rw [Category.assoc, ← Category.assoc (spMap f ≫ z), hx', Category.assoc, Category.assoc, hs,
          ← Category.assoc (spMap _) (jK _), ArcExtends.spMap_jK hG, Category.assoc, ← Category.assoc (spMap gV),
          ArcExtends.spMap_jK hgV, Category.assoc])
    exact ⟨χ, hχ.symm, hE V hV φ gV hgV χ hχ.symm⟩
  obtain ⟨χ, hχ, -⟩ := GlobalTheory.extension_descends_of_isIntegral _ R₂ _ _ hG hint C.X (y ≫ C.j) (χ₂ ≫ π)
    (by rw [← Category.assoc, hχ₂, hx'])
  exact ⟨χ, hχ⟩
end GlobalTheory.TorRef
