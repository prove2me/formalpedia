-- Prove2me | solution 1 for GlobalTheory.FlagValuationRings.ch2Deg_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:22:30.766646+00:00
-- url     : https://prove2.me/submissions/7b0bf251-f64a-45d5-a89a-cb6ff3caafcb

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_9f.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneCompOfIsGrpPullback
import Definitions.hex_80.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaPullbackComposite
import Definitions.hex_06.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsHodgeCh2Omega
import Definitions.hex_df.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRegularCoverOfAlteration
import Definitions.hex_ea.hex_18.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SecondChernDegreeVanishesTrueSurfaces
import Definitions.hex_e2.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecondChernDegreeFubiniStudyLine
import Definitions.hex_12.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTwoEmbeddingsOfTranscendental
import Definitions.hex_ce.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedMetricPullbackIsometric
import Definitions.hex_b3.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticCurveSubbundleCover
import Definitions.hex_1a.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagExtensionOfSubbundle
import Definitions.hex_29.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsModifFlag
import Definitions.hex_3a.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsDualRiemann
import Definitions.hex_91.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRiemannDataPull
import Definitions.hex_f3.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBcFiniteOfIso
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_56.hex_06.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_Integral
import Definitions.hex_f9.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernTwoDegreeZeroHodgePullback
import Theorems.hex_8d.hex_31.Thm_GlobalTheory_FlagValuationRings_nonempty_flag
import Theorems.hex_1a.hex_0a.Thm_GlobalTheory_FlagValuationRings_valuationRing_stalk
import Theorems.hex_3f.hex_0c.Thm_GlobalTheory_FlagValuationRings_isCInf_of_discrete
import Theorems.hex_00.hex_bf.Thm_GlobalTheory_FlagValuationRings_isFlagCh2_pull_zero
import Theorems.hex_b3.hex_20.Thm_GlobalTheory_FlagValuationRings_exists_order
import Theorems.hex_1c.hex_2f.Thm_GlobalTheory_FlagValuationRings_isArithVar_order
import Theorems.hex_4e.hex_36.Thm_GlobalTheory_FlagValuationRings_discrete_order
import Theorems.hex_dc.hex_3b.Thm_P2M_GlobalTheory_FlagValuationRings_toSpec__comp_e93aa417acdd
import Theorems.hex_e6.hex_23.Thm_GlobalTheory_FlagValuationRings_exists_isPull_cancel
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_94.hex_70.Thm_GlobalTheory_AbLaw_SecOn_finite
import Theorems.hex_3c.hex_68.Thm_GlobalTheory_AbelianLocusNormalisation_exists_pull
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_34.hex_56.Thm_GlobalTheory_AdicColimit_IsAdicColimit_hom_ext
import Theorems.hex_fe.hex_c6.Thm_GlobalTheory_AdicColimit_IsAdicColimit_of_iso
import Theorems.hex_77.hex_1b.Thm_GlobalTheory_AmpPull_exists_pull
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_25.hex_44.Thm_GlobalTheory_BaseExpansionExists_exists_pull
import Theorems.hex_3a.hex_dc.Thm_GlobalTheory_ChTwoModel_eq_of_isFlagCh2
import Theorems.hex_98.hex_e2.Thm_GlobalTheory_ClosedPts_exists_pull
import Theorems.hex_6d.hex_93.Thm_GlobalTheory_CommPairing_exists_pull
import Theorems.hex_40.hex_28.Thm_GlobalTheory_CommutatorPairing_exists_pull
import Theorems.hex_c4.hex_c3.Thm_GlobalTheory_Conormal_map_comp
import Theorems.hex_5a.hex_ee.Thm_GlobalTheory_CoverGlue_hom_ext
import Theorems.hex_3b.hex_c9.Thm_GlobalTheory_CurveDens_IsCosSq_symm
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_b5.hex_71.Thm_GlobalTheory_Descent_finite
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_64.hex_d6.Thm_GlobalTheory_EndAlg_exists_pull
import Theorems.hex_b7.hex_10.Thm_GlobalTheory_Ex_ArcF_charZero
import Theorems.hex_6e.hex_e3.Thm_GlobalTheory_Ex_Full_charZero
import Theorems.hex_28.hex_88.Thm_GlobalTheory_Ex_Mono_exists_pull
import Theorems.hex_66.hex_fa.Thm_GlobalTheory_ExactSeq_finite
import Theorems.hex_50.hex_83.Thm_GlobalTheory_FamInt_exists_pull
import Theorems.hex_8e.hex_d8.Thm_GlobalTheory_FamilyModel_exists_pull
import Theorems.hex_2b.hex_6e.Thm_GlobalTheory_FlagZ_charZero
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_0c.hex_98.Thm_GlobalTheory_FrameGen_exists_pull
import Theorems.hex_34.hex_33.Thm_GlobalTheory_FramePull_exists_pull
import Theorems.hex_2f.hex_dd.Thm_GlobalTheory_Frames_NonzeroGenerates_exists_pull
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_GBasis_exists_pull
import Theorems.hex_38.hex_0f.Thm_GlobalTheory_GenScheme_hom_ext
import Theorems.hex_17.hex_9b.Thm_GlobalTheory_GeneratorLaw_Rep_inv
import Theorems.hex_33.hex_ae.Thm_GlobalTheory_GenericFibreSections_exists_pull
import Theorems.hex_3d.hex_01.Thm_GlobalTheory_GenericSectionBasis_HasBasis_of_iso
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_57.hex_ab.Thm_GlobalTheory_GroupGlue_MulCompat_inv
import Theorems.hex_ed.hex_51.Thm_GlobalTheory_HodgePull_form_omegaBase
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_d1.hex_ef.Thm_GlobalTheory_IsLatticeEmb_finite
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_56.hex_53.Thm_GlobalTheory_KernelYoneda_hom_ext
import Theorems.hex_e0.hex_59.Thm_GlobalTheory_LevelGroup_Grp_finite
import Theorems.hex_c7.hex_5e.Thm_GlobalTheory_LieVB_isVB_omega
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_6d.hex_a3.Thm_GlobalTheory_MatchCoord_MeetsOpens_hom_ext
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_e0.hex_01.Thm_GlobalTheory_ModelJoin_exists_pull
import Theorems.hex_67.hex_ff.Thm_GlobalTheory_ModelSum_exists_pull
import Theorems.hex_27.hex_e5.Thm_GlobalTheory_ModelSum_map_comp
import Theorems.hex_b3.hex_b0.Thm_GlobalTheory_Models_Inhab_exists_pull
import Theorems.hex_03.hex_04.Thm_GlobalTheory_ModuliChart_exists_pull
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_48.hex_84.Thm_GlobalTheory_MulSplit_Descends_of_iso
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_48.hex_fb.Thm_GlobalTheory_NormMulUniv_exists_pull
import Theorems.hex_89.hex_09.Thm_GlobalTheory_PPAS_exists_isDualRiemann
import Theorems.hex_27.hex_26.Thm_GlobalTheory_PPAS_exists_pull
import Theorems.hex_86.hex_6a.Thm_GlobalTheory_PPAS_isVB_omega
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_3b.hex_89.Thm_GlobalTheory_PointwiseRegular_hom_ext
import Theorems.hex_e2.hex_dd.Thm_GlobalTheory_PrimitiveOverField_Ac_of_iso
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_46.hex_36.Thm_GlobalTheory_Published_AbMulNSt_finite
import Theorems.hex_d2.hex_87.Thm_GlobalTheory_Published_FormalAlgebraisation_Morphisms_hom_ext
import Theorems.hex_73.hex_cf.Thm_GlobalTheory_PushInv_exists_pull
import Theorems.hex_34.hex_70.Thm_GlobalTheory_QCoh_IsFiniteQC_of_iso
import Theorems.hex_fc.hex_8b.Thm_GlobalTheory_QCoh_IsFlatOver_of_iso
import Theorems.hex_07.hex_d9.Thm_GlobalTheory_QuotientDescent_hom_ext
import Theorems.hex_ac.hex_5b.Thm_GlobalTheory_RelExp_HolAt_inv
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_5a.hex_08.Thm_GlobalTheory_RigidSections_exists_pull
import Theorems.hex_ef.hex_96.Thm_GlobalTheory_SS_ArcInf_IsChart_hom_ext
import Theorems.hex_35.hex_07.Thm_GlobalTheory_SS_ArcInf_Red_inv
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_7d.hex_4a.Thm_GlobalTheory_SS_OrdMono_exists_pull
import Theorems.hex_a6.hex_ac.Thm_GlobalTheory_SecPullIso_exists_pull
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_ac.hex_42.Thm_GlobalTheory_SecTwist_Bas_of_iso
import Theorems.hex_d4.hex_67.Thm_GlobalTheory_SectionLimit_exists_pull
import Theorems.hex_da.hex_95.Thm_GlobalTheory_SectionRing_isDomain
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d8.hex_da.Thm_GlobalTheory_Serre_IsLinearPullback_of_iso
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_e2.hex_e2.Thm_GlobalTheory_SiegelComparison_exists_pull
import Theorems.hex_fd.hex_0a.Thm_GlobalTheory_Specialise_LocAt_hom_ext
import Theorems.hex_94.hex_df.Thm_GlobalTheory_Specialise_Specializes_inv
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_63.hex_e1.Thm_GlobalTheory_SpreadSec_exists_pull
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_c7.hex_97.Thm_GlobalTheory_SymFrame_HasGen_inv
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ec.hex_e8.Thm_GlobalTheory_ThetaCompare_Reg_inv
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_8a.hex_d6.Thm_GlobalTheory_TorsionQk_exists_pull
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_5c.hex_f3.Thm_GlobalTheory_TorusConst_valuationRing_stalk
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_73.hex_7f.Thm_GlobalTheory_UT_EndBaseChange_exists_pull
import Theorems.hex_9e.hex_35.Thm_GlobalTheory_UT_PhiOrder_Rep_inv
import Theorems.hex_7d.hex_b1.Thm_GlobalTheory_UT_SymFrame_GRep_inv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_c5.hex_c6.Thm_GlobalTheory_UU_exists_pull
import Theorems.hex_21.hex_56.Thm_GlobalTheory_UnitSec_exists_pull
import Theorems.hex_d6.hex_b1.Thm_GlobalTheory_VB_IsMaxSubDeg_of_iso
import Theorems.hex_d8.hex_45.Thm_GlobalTheory_VB_IsVB_of_iso
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_14.hex_4d.Thm_GlobalTheory_VB_IsVB_rank_unique
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_82.hex_2c.Thm_GlobalTheory_VMetric_isFlagCh2_ofIso
import Theorems.hex_5c.hex_27.Thm_GlobalTheory_VMetric_isIsometry_iff
import Theorems.hex_6b.hex_7f.Thm_GlobalTheory_Vert_FiniteLenCoh_of_iso
import Theorems.hex_83.hex_04.Thm_GlobalTheory_Vert_FiniteLenTwists_of_iso
import Theorems.hex_14.hex_7c.Thm_GlobalTheory_Vert_Flag_Adjacent_symm
import Theorems.hex_df.hex_81.Thm_GlobalTheory_Vert_Flag_SameStep_symm
import Theorems.hex_57.hex_40.Thm_GlobalTheory_VeryAmplePow_exists_pull
import Theorems.hex_2f.hex_45.Thm_GlobalTheory_WeightFamily_Reading_Isometric_ofIso
import Theorems.hex_22.hex_34.Thm_GlobalTheory_WeightPoint_HasWtGen_inv
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_65.hex_2c.Thm_GlobalTheory_Weight_StrictPos_ofIso
import Theorems.hex_58.hex_66.Thm_GlobalTheory_ZH_PowSec_Reg_inv
import Theorems.hex_10.hex_34.Thm_GlobalTheory_ZH_SeriesAtPoint_exists_pull
import Theorems.hex_3a.hex_5e.Thm_GlobalTheory_ZH_TestVal_charZero
import Theorems.hex_e1.hex_6b.Thm_GlobalTheory_ZH_TorusVal_NormIs_inv
import Theorems.hex_75.hex_d4.Thm_GlobalTheory_ZH_TwSec_exists_pull
import Theorems.hex_a8.hex_d2.Thm_GlobalTheory_ZH_WeightZeroUnit_charZero
import Theorems.hex_59.hex_4c.Thm_GlobalTheory_ZJ_Core_Test_charZero
import Theorems.hex_39.hex_d0.Thm_GlobalTheory_ZM_SFam_hom_ext
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_75.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_LowU_inv
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_12.hex_3d.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Nb_finite
import Theorems.hex_4f.hex_61.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Nb_isDomain
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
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
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory NumberField
open GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.Cartier GlobalTheory.Points GlobalTheory.HermFrame
open GlobalTheory GlobalTheory.FlagValuationRings
variable {k : Type} [CommRing k] {X Y : Scheme.{0}} {p : X ⟶ Sp k} {q : Y ⟶ Sp k} {E : X.Modules} {r : ℕ}
namespace GlobalTheory.FlagValuationRings
theorem _root_.solution : GlobalTheory.CovTop.Hypotheses2 → GlobalTheory.Published.RegularAlteration → ∀ (K : Type) [Field K] [NumberField K] (E : PPAS (Sp (𝓞 K))), E.HasTheta → ∀ (k : Type) [CommRing k] (Y : Scheme.{0}) (p : Y ⟶ Sp k) [IsIntegral Y], IsRegSurf p → ∀ (q : Y ⟶ Sp (𝓞 K)) (Q : PPAS Y) (φ : Q.A.left ⟶ E.A.left), Q.IsPull E q φ → ∀ h : VMetric p (LieVB.omega Q.A) Q.g, Q.IsHodge h → h.IsCInfNorm → ∀ a : ℝ, h.IsCh2Deg a → a = 0 := by
  intro HP _ K _ _ E _ k _ Y p _ hY q Q φ hQ h H _ a ha
  have := hY.isDomain
  have := hY.finite
  have := hY.toIsArithVar.charZero
  obtain ⟨R, _, _, _, _, a', b', c, h₁, h₂⟩ := exists_order
    ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop).hom ((Scheme.ΓSpecIso (.of (𝓞 K))).inv ≫ q.appTop).hom
  let π : Y ⟶ Sp R := Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom c)
  have w₁ : π ≫ spMap a' = p := by
    rw [← toSpecΓ_comp p, Category.assoc, spMap, ← Spec.map_comp]
    exact congrArg (fun t => Y.toSpecΓ ≫ Spec.map t) (CommRingCat.hom_ext h₁)
  have w₂ : π ≫ spMap b' = q := by
    rw [← toSpecΓ_comp q, Category.assoc, spMap, ← Spec.map_comp]
    exact congrArg (fun t => Y.toSpecΓ ≫ Spec.map t) (CommRingCat.hom_ext h₂)
  obtain ⟨P, ψ, hg, hP⟩ := PPAS.exists_pull _ _ E (spMap b')
  obtain ⟨χ, hχ⟩ := exists_isPull_cancel hP (w₂.symm ▸ hQ)
  have hg' : Q.g = P.g :=
    Q.isVB_omega.rank_unique ((P.isVB_omega.pullback π).of_iso (ShFam.Pad.omegaPullIso hχ))
  obtain ⟨fl₀⟩ := nonempty_flag (valuationRing_stalk (𝓞 K)) _ _ E.isVB_omega
  have fl : Vert.Flag (LieVB.omega P.A) P.g :=
    hg.symm ▸ (fl₀.pull (spMap b')).ofIso (ShFam.Pad.omegaPullIso hP)
  obtain ⟨h₀, H₀⟩ := PPAS.exists_isDualRiemann k _ (spMap a') P _ Real.pi_pos
  have hd := discrete_order a'
  have hC := isCInf_of_discrete hd h₀
  have z := isFlagCh2_pull_zero HP.p4 (isArithVar_order a') hY.toIsArithVar hd hC fl π w₁
  have I := HodgePull.form_omegaBase k _ _ Y p π w₁ P Q χ hχ.1 hg' hχ _ h₀ h H₀ H
  clear H
  revert h
  rw [hg']
  intro h _ ha I
  have I' : (h₀.pull π w₁).IsIsometry h (ShFam.Pad.omegaPullIso hχ) := I
  have hC' : h.IsCInf := by
    rw [(VMetric.isIsometry_iff _).1 I']
    exact (hC.pull π w₁).map _
  exact ChTwoModel.eq_of_isFlagCh2 hY ha
    ((VMetric.isFlagCh2_ofIso k Y p _ _ _ _ _ _ (hC.pull π w₁) hC' _ 0 I').1 z)
end GlobalTheory.FlagValuationRings
