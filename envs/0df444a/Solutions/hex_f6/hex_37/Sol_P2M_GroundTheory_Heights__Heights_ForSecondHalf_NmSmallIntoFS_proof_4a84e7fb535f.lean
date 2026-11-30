-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ForSecondHalf_NmSmallIntoFS_proof_4a84e7fb535f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:40:37.94557+00:00
-- url     : https://prove2.me/submissions/c6d3c903-13f2-4a68-be4d-bd178813da17

import Mathlib
import Definitions.hex_29.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_StNmSmallIntoFS
import Definitions.hex_ff.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PConductor
import Definitions.hex_5a.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSecEq
import Definitions.hex_4e.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMetricMaxComparison
import Definitions.hex_a0.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_PNmSmallIntoFS
import Theorems.hex_3a.hex_52.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_NmSmallIntoFSProof_form_mul_mem_chartLat_99000b476f58
import Theorems.hex_58.hex_86.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_NmSmallIntoFSProof_secM_le_chartLat_5a81ece23a1d
import Theorems.hex_78.hex_76.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_NmSmallIntoFSProof_monomial_mul_mem_chartLatNm_c3e1a23ebfb1
import Theorems.hex_6b.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_NmSmallIntoFSProof_norm_eval_le_fs_2a2d97ce9c1f
import Theorems.hex_ef.hex_0a.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_NmSmallIntoFSProof_mon_mul_h_le_021c673bb2d5
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_45.hex_14.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRational_proof_c27e72dcc134
import Theorems.hex_cf.hex_84.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRegular_proof_e9bfb864d7e9
import Theorems.hex_e9.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivCycleSupport_proof_d61a65c793bb
import Theorems.hex_23.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivPrincipalDegree_proof_91cbdf9130a4
import Theorems.hex_84.hex_06.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_EventuallyPolyShift_proof_788f8a1a83b2
import Theorems.hex_b0.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_EventuallyPolyUnique_proof_e0340555c578
import Theorems.hex_2e.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ExistsForm_proof_d5dace6f400d
import Theorems.hex_25.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_GradedFinite_proof_4a0254b94345
import Theorems.hex_d5.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbAddBlock_proof_430964d65828
import Theorems.hex_fc.hex_48.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbDegreeBound_proof_bc085c65b8cd
import Theorems.hex_76.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbExactDivide_proof_2cb040962af2
import Theorems.hex_ce.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbIrrelevantZero_proof_ecf8ad090624
import Theorems.hex_38.hex_76.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumAdd_proof_059e7dc472f4
import Theorems.hex_92.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumBaseChange_proof_a61ca187712b
import Theorems.hex_c5.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumBase_proof_7031e1a11260
import Theorems.hex_f8.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumSymm_proof_70e6ef43d2f0
import Theorems.hex_b6.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumUnique_proof_a93d885aebf6
import Theorems.hex_a2.hex_00.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumZeroSlot_proof_c5f44b3a0cb0
import Theorems.hex_ec.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_MixedDiffConst_proof_3f3db06eb8f6
import Theorems.hex_a8.hex_46.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_MultEqualsCoeff_proof_7c9b0279ef2d
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab
import Theorems.hex_70.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_proof_c7e248874611
import Theorems.hex_99.hex_19.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PolyOfDiffs_proof_8e68944cb141
import Theorems.hex_1e.hex_02.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PrimeFiltration_proof_ad209974f87b
import Theorems.hex_1d.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ProductWithProjectiveSpace_proof_878b39cc99c3
import Theorems.hex_dc.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ProjectionFormulaDegree_proof_0aacacc92e0d
import Theorems.hex_6f.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RelevantPrimeDimGe_proof_f3a1f51a2659
import Theorems.hex_0a.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameHilbFn_proof_75a7cbad319e
import Theorems.hex_2d.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameIntNum_proof_50f5ecdcc75d
import Theorems.hex_eb.hex_07.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameMultiHomog_proof_0a47e7848016
import Theorems.hex_04.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameMultiProjPrime_proof_175cae7f6f64
import Theorems.hex_a9.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_SplitRelDeg_proof_9b289c5f4e63
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_2f.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_fsScaled_a_47d0e9a3573d
import Theorems.hex_1a.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_fsScaled_h_86da084f10d0
import Theorems.hex_8c.hex_36.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Conductor_proof_bcd132a22805
import Theorems.hex_5f.hex_f3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ConstantShift_proof_a5e476ddade5
import Theorems.hex_a5.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DegLTGrowth_proof_525f96c4cfdc
import Theorems.hex_20.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_EventualPolynomial_proof_d71a9f72ffb5
import Theorems.hex_7c.hex_ab.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FiltrationHilbSum_proof_901599275078
import Theorems.hex_cb.hex_44.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_G3_proof_d32982fffe6d
import Theorems.hex_b9.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_G4_proof_45e4e3e1c269
import Theorems.hex_00.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_HilbertDimZero_proof_935b4911a71d
import Theorems.hex_ae.hex_68.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_HilbertIncrement_proof_ddd57b5a829d
import Theorems.hex_c6.hex_08.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_HilbertPrime_proof_fb04600de6ab
import Theorems.hex_4e.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_IntersectionRecursion_proof_ca8a6143516b
import Theorems.hex_74.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MetricMaxComparison_proof_127d48a07573
import Theorems.hex_4d.hex_12.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MixedNumberPolynomial_proof_ede43e0d059c
import Theorems.hex_bd.hex_46.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ModulesFromPrimes_proof_78b271f116d0
import Theorems.hex_ef.hex_85.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MultigradedFiltration_proof_7648869e9d91
import Theorems.hex_4f.hex_37.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MultigradedHilbertPolynomial_proof_7a4174071d37
import Theorems.hex_d4.hex_22.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NmSectionsRational_proof_c7312c906609
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_54.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RankOfSections_proof_eb1b90cb3307
import Theorems.hex_00.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SecEq_proof_7930d411c141
import Theorems.hex_9f.hex_15.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_aeval_chartMon_95ad28bb0ead
import Theorems.hex_46.hex_25.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_chartMon_a45d3a5ba838
import Theorems.hex_98.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_congr_710959e0169d
import Theorems.hex_66.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_mul_ab632a27f9f6
import Theorems.hex_5b.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_pow_6b433dca7f3d
import Theorems.hex_91.hex_48.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_proof_02c01d2f651c
import Theorems.hex_95.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_UpperNormalisation_proof_a77085229267
import Theorems.hex_f4.hex_db.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_UpperNormalisation_secM_le_chartLat_53806c707f73
import Theorems.hex_cd.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_AmpleCover_proof_9c746f6df5fd
import Theorems.hex_d3.hex_90.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_AmpleTwistLocal_proof_820eda5b4c8e
import Theorems.hex_a7.hex_e6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_CechDSq_proof_00587d327cc8
import Theorems.hex_71.hex_58.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_CechExact_proof_3af6e4d7b86c
import Theorems.hex_94.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_CechFlat_proof_1572b6c060da
import Theorems.hex_13.hex_6b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_CechTop_proof_df941c76f478
import Theorems.hex_05.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_Cech_Cone_proof_4ccb95f0860f
import Theorems.hex_45.hex_60.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_Cech_Transport_proof_0f907ba81f5e
import Theorems.hex_96.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_CohomRetract_proof_5cc87108e672
import Theorems.hex_2a.hex_26.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_ConservationOfDegree_proof_db64cf607e58
import Theorems.hex_7b.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_DegLocExact_proof_44434063569b
import Theorems.hex_6b.hex_23.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_Domination_Conductor_proof_360c8994b5ee
import Theorems.hex_75.hex_48.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_Domination_Generic_proof_f0afc2d97b29
import Theorems.hex_c9.hex_10.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_Domination_Normal_proof_52035cac6f86
import Theorems.hex_50.hex_8f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_Domination_proof_6b64442cb5fb
import Theorems.hex_c6.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_Extension_proof_3fa22c8847fa
import Theorems.hex_06.hex_28.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_FiniteSections_proof_b571ce01cf9f
import Theorems.hex_3a.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_FiniteTwists_proof_4ffbf9f6a4ae
import Theorems.hex_f3.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_GeneratedAmple_proof_e73bd37872a0
import Theorems.hex_ed.hex_27.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_Generated_proof_7390091ed2be
import Theorems.hex_24.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_GradedPres_proof_b3e19960dbe1
import Theorems.hex_5b.hex_05.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_GradedULift_proof_dc41915b49ab
import Theorems.hex_17.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_HilbertPoint_proof_36cd01184c2a
import Theorems.hex_0c.hex_0a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_HilbertPositive_proof_3bcdb4af9ee8
import Theorems.hex_ed.hex_57.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_NefGeneric_proof_6f0dcd651c02
import Theorems.hex_ef.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_NefPlusAmple_proof_e40df428f473
import Theorems.hex_d0.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_NefRestrict_proof_5f3005d2aa4f
import Theorems.hex_07.hex_7a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_PrimeFiltration_Exists_proof_9fa489fa0269
import Theorems.hex_a5.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_PrimeFiltration_Irrelevant_proof_a0f9d6421b8f
import Theorems.hex_e7.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_PrimeFiltration_Point_proof_d22f31b4a055
import Theorems.hex_d3.hex_29.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_PrimeFiltration_Restrict_proof_9254d696b6ca
import Theorems.hex_67.hex_91.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_PrimeFiltration_proof_a5d328fa8b19
import Theorems.hex_56.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_ProjDegreePositive_pos_6be530f4ed5d
import Theorems.hex_41.hex_ca.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_ProjDegreePositive_proof_1f3380cc981a
import Theorems.hex_7d.hex_97.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_RestrictTwist_proof_16e6dc336e3c
import Theorems.hex_56.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_Restriction_proof_d94c101ca059
import Theorems.hex_72.hex_4e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_proof_847acfcecbba
import Theorems.hex_dc.hex_01.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_proof_b9c6d1bb4b93
import Theorems.hex_31.hex_15.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SerreFinite_proof_2527071963fc
import Theorems.hex_77.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SerreFree_proof_ac2b09c37d14
import Theorems.hex_79.hex_b8.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SerreOnto_proof_0bf9afe57585
import Theorems.hex_de.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SerrePoly_LaurentCohom_proof_b93810c6f4c0
import Theorems.hex_f7.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SerrePoly_Laurent_proof_5c4793350b99
import Theorems.hex_05.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SerrePoly_proof_8b6db6195202
import Theorems.hex_14.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SerreTail_proof_a20264a24830
import Theorems.hex_34.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SerreVanish_proof_0500a1a6c152
import Theorems.hex_a9.hex_36.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_StepData_JProper_proof_0fc41ca14e1a
import Theorems.hex_c3.hex_73.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_StepThree_Away_proof_a384ccc3ade0
import Theorems.hex_09.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_StepThree_OnW_proof_46b512c3d2e2
import Theorems.hex_01.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_StepThree_proof_86e6a81a9fdf
import Theorems.hex_c7.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SubvarDrop_proof_4b488f96c14b
import Theorems.hex_08.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SurjectiveClosed_proof_00af9cf61dad
import Theorems.hex_7d.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TwistFinite_proof_527af9a8cf9b
import Theorems.hex_a5.hex_3f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TwistSections_proof_af54bc9ab3cf
import Theorems.hex_1a.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TwistVanish_proof_0d13fb95bbdf
import Theorems.hex_d2.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleTwistGenerated_proof_b8dbd03ac051
import Theorems.hex_e2.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_Model_FiniteIntegralClosure_proof_161a5b5938fc
import Theorems.hex_07.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_AssociatedMultiHomogPrime_proof_749a219c930b
import Theorems.hex_57.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlockAdjoinPrime_proof_5bce0e875870
import Theorems.hex_f2.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ColonMultiHomog_proof_89514dc80a8c
import Theorems.hex_9c.hex_66.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ConservationOfNumberLE_proof_387d54420c16
import Theorems.hex_26.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ConservationOfNumber_proof_6bf074de633c
import Theorems.hex_51.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_CutByEffectiveDivisor_proof_d4a5ba733edb
import Theorems.hex_79.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_CutByForm_proof_b44260dcf444
import Theorems.hex_54.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_CutPieces_proof_0d2ae38a67a0
import Theorems.hex_12.hex_16.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DegLTClosure_proof_64088810f424
import Theorems.hex_13.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DegLTEventuallyConst_proof_42eb709a2798
import Theorems.hex_1d.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DegLTOfUnitSteps_proof_41122ca94b7b
import Theorems.hex_f9.hex_17.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DiffStepExpansion_proof_58c438165979
import Theorems.hex_e8.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DimStrictDrop_proof_15777780f510
import Theorems.hex_1a.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DivCycleFiniteSupport_proof_010201f3d63e
import Theorems.hex_80.hex_90.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DivCycleMul_proof_5282581d8898
import Theorems.hex_cb.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_EffectiveCase_proof_2840aa95fc22
import Theorems.hex_53.hex_11.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_EffectiveShift_proof_646ba4495f03
import Theorems.hex_09.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_EventualValueFacts_proof_11bc4474d04d
import Theorems.hex_11.hex_72.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FiltrationStepHilb_proof_9860939069fd
import Theorems.hex_cb.hex_3d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FiltrationStepLength_proof_86d6f2aa590e
import Theorems.hex_88.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericCycleCorresp_proof_721ec022f47c
import Theorems.hex_5e.hex_24.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericDimBound_proof_f8c74c67c7b2
import Theorems.hex_1e.hex_35.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericFibProps_proof_2daf7a7447fa
import Theorems.hex_d5.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericPieceRank_proof_7cb93377162e
import Theorems.hex_ad.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GradedPieceFree_proof_1de8e556616d
import Theorems.hex_8f.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GradedPieceQuot_proof_ce5357543371
import Theorems.hex_a3.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HilbDegBound_proof_217df29a6fd6
import Theorems.hex_79.hex_05.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HilbFnCut_proof_a651fe2909d2
import Theorems.hex_51.hex_47.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HilbFnVanishBlock_proof_30f55825ab61
import Theorems.hex_df.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumAddFirst_proof_325536bdb97b
import Theorems.hex_5e.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumAssoc_proof_dc97b3a45d1b
import Theorems.hex_5e.hex_88.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumOfFiltration_proof_3beeaac7352f
import Theorems.hex_a3.hex_99.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumVanish_proof_7f139f099c8c
import Theorems.hex_0d.hex_68.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MaximalIdealHeightFG_proof_60a444887d99
import Theorems.hex_06.hex_57.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MinimalPrimeMultiHomog_proof_00f169244e2b
import Theorems.hex_ca.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MixedDiffLinear_proof_c8fa9d60a210
import Theorems.hex_41.hex_40.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MultAtPrimeAtMinimal_proof_af70a5a37a53
import Theorems.hex_62.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MultiHomogPrimeCriterion_proof_5052a3ab7930
import Theorems.hex_21.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PrimeFiltration_proof_b2d01b14f6ac
import Theorems.hex_c6.hex_16.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_RelevantDimGe_proof_edf5b5ec95d4
import Theorems.hex_31.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_Representative_proof_61b56da860aa
import Theorems.hex_b4.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ShiftByUniformiser_proof_6c6707f798bb
import Theorems.hex_94.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialCycleEval_proof_017382fa96cd
import Theorems.hex_23.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialDimBound_proof_548075edbce9
import Theorems.hex_27.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialIdealCorresp_proof_bd738eb41ba7
import Theorems.hex_77.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialIdealMultiHomog_proof_41306882bd1b
import Theorems.hex_79.hex_79.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialIdealSurj_proof_5a2bf0b15861
import Theorems.hex_32.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialMultAt_proof_48501fc8ffc0
import Theorems.hex_70.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialPieceRank_proof_72f9ec9b0a7a
import Theorems.hex_1c.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialQuotDim_proof_5536281ab8d6
import Theorems.hex_0c.hex_05.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SupSpanMultiHomog_proof_861d53cbe2c3
import Theorems.hex_07.hex_32.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_TopDimMinimal_proof_02dfc18e0d04
import Theorems.hex_fc.hex_d1.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_UniformiserCase_proof_3d83087b97ab
import Theorems.hex_4c.hex_02.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_VerticalDivisorsCommute_proof_79421367f623
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ForSecondHalf
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry GroundTheory.Heights₂.Heights.HilbertSamuel MvPolynomial
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionBounded
noncomputable section
set_option linter.unusedSectionVars false
open NmSmallIntoFSProof
namespace GroundTheory.Heights₂.Heights.ForSecondHalf
namespace NmSmallIntoFS
theorem _root_.solution : NmSmallIntoFS.Statement := by
  classical
  intro K _ ι _ Ω _ y D A hV hbir hA
  have hy : ∀ k, ∃ i, y ⟨k, i⟩ ≠ 0 := by
    intro k
    obtain ⟨i, hi⟩ := hV.2.1.2.2 k
    refine ⟨i, fun h0 => hi ?_⟩
    show (X ⟨k, i⟩ : MRing ι) ∈ RingHom.ker (mConeMap y)
    rw [RingHom.mem_ker]
    simp [mConeMap, h0]
  choose i₀ hi₀ using hy
  obtain ⟨M, hM1, haM⟩ : ∃ M : ℕ, 1 ≤ M ∧ ∀ k, A.a k ≤ M := by
    refine ⟨1 + ∑ k, (A.a k).toNat, by omega, fun k => ?_⟩
    have h1 : (A.a k).toNat ≤ ∑ k, (A.a k).toNat :=
      Finset.single_le_sum (f := fun k => (A.a k).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    have h2 := Int.self_le_toNat (A.a k)
    omega
  let e : K → ℕ := fun k => (M - A.a k).toNat
  have he : ∀ k, (e k : ℤ) = M - A.a k := fun k => Int.toNat_of_nonneg (by linarith [haM k])
  obtain ⟨k₀, c, hc, hc0, hcond⟩ := Conductor.proof SecEq.proof K ι Ω y (fun _ => M) (fun _ => hM1)
    (fun k => ⟨i₀ k, hi₀ k⟩) hbir
  obtain ⟨CA, hCA1, hCA⟩ := MetricMaxComparison.proof K ι A hA
  let c' := c * chartMon i₀ (fun _ => M)
  have hc' : IsMultiHomog c' (fun _ => (k₀ + 1) * M) :=
    homog_congr (homog_mul hc (homog_chartMon i₀ _)) fun κ => by simp only [Pi.add_apply]; ring
  have hmon0 : ∀ d : K → ℕ, aeval y (chartMon i₀ d) ≠ 0 := fun d => by
    rw [aeval_chartMon]
    exact Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (hi₀ k)
  refine ⟨M, k₀ + 1, max 1 (max CA (coeffNorm c')), hM1, le_max_left _ _, fun C hC τ => ?_⟩
  have hC1 : 1 ≤ C := (le_max_left _ _).trans hC
  have hCA' : CA ≤ C := ((le_max_left _ _).trans (le_max_right _ _)).trans hC
  have hcn : coeffNorm c' ≤ C := ((le_max_right _ _).trans (le_max_right _ _)).trans hC
  let u := aeval y c' * aeval y (chartMon i₀ e) ^ τ
  have hu : u ≠ 0 := mul_ne_zero (by simp only [c', map_mul]; exact mul_ne_zero hc0 (hmon0 _))
    (pow_ne_zero _ (hmon0 e))
  have hmem : ∀ s ∈ chartLatNm y A.a τ, u * s ∈ chartLat y (fsScaled ι C).a (M * (τ + (k₀ + 1))) := by
    intro s hs
    rw [fsScaled_a]
    have h1 := hcond τ _ (monomial_mul_mem_chartLatNm y A.a M e he i₀ τ hs)
    have h3 := form_mul_mem_chartLat y (secM_le_chartLat y ((τ + k₀) * M) h1) (homog_chartMon i₀ (fun _ => M))
    have e1 : u * s = aeval y (chartMon i₀ fun _ => M) * (aeval y c * (aeval y (chartMon i₀ e) ^ τ * s)) := by
      simp only [u, c', map_mul]
      ring
    have e2 : M * (τ + (k₀ + 1)) = (τ + k₀) * M + M := by ring
    rw [e1, e2]
    exact h3
  have hsmall : ∀ s, IsSmallH (mCoordIdeal y) y A τ s →
      IsSmallH (mCoordIdeal y) y (fsScaled ι C) (M * (τ + (k₀ + 1))) (u * s) := by
    intro s hs dg dh g h z hg hh hdeg hrep hz
    have key := hs dg (fun κ => (k₀ + 1) * M + τ * e κ + dh κ) g (c' * chartMon i₀ e ^ τ * h) z hg
      (homog_congr (homog_mul (homog_mul hc' (homog_pow (homog_chartMon i₀ e) τ)) hh)
        fun κ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul])
      (fun κ => by
        have h1 := hdeg κ
        simp only [fsScaled_a] at h1
        push_cast at h1 ⊢
        linear_combination h1 - (τ : ℤ) * he κ)
      (by rw [hrep]; simp only [u, map_mul, map_pow]; ring) hz
    simp only [map_mul, map_pow, norm_mul, norm_pow] at key
    rw [fsScaled_h ι (by linarith) z]
    have hF : 0 ≤ (fsH ι).h z := ((fsH ι).pos z hz.1).le
    have hCF : 0 ≤ C * (fsH ι).h z := mul_nonneg (by linarith) hF
    have b1 : ‖eval z (map (Int.castRingHom ℂ) c')‖ ≤ (C * (fsH ι).h z) ^ ((k₀ + 1) * M) := by
      refine (norm_eval_le_fs hz.1 hc').trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (hcn.trans (le_self_pow₀ hC1 (by positivity))) (pow_nonneg hF _)
    have b2 : ‖eval z (map (Int.castRingHom ℂ) (chartMon i₀ e))‖ * A.h z ≤ (C * (fsH ι).h z) ^ M := by
      refine (mon_mul_h_le A (by linarith) hCA M e he i₀ hz.1).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (hCA'.trans (le_self_pow₀ hC1 (by omega))) (pow_nonneg hF _)
    calc ‖eval z (map (Int.castRingHom ℂ) g)‖
        ≤ ‖eval z (map (Int.castRingHom ℂ) c')‖ * ‖eval z (map (Int.castRingHom ℂ) (chartMon i₀ e))‖ ^ τ *
            ‖eval z (map (Int.castRingHom ℂ) h)‖ * A.h z ^ τ := key
      _ = ‖eval z (map (Int.castRingHom ℂ) h)‖ * (‖eval z (map (Int.castRingHom ℂ) c')‖ *
            (‖eval z (map (Int.castRingHom ℂ) (chartMon i₀ e))‖ * A.h z) ^ τ) := by ring
      _ ≤ ‖eval z (map (Int.castRingHom ℂ) h)‖ * ((C * (fsH ι).h z) ^ ((k₀ + 1) * M) *
            ((C * (fsH ι).h z) ^ M) ^ τ) := by
        have h0 : 0 ≤ ‖eval z (map (Int.castRingHom ℂ) (chartMon i₀ e))‖ * A.h z :=
          mul_nonneg (norm_nonneg _) (A.pos z hz.1).le
        exact mul_le_mul_of_nonneg_left (mul_le_mul b1 (pow_le_pow_left₀ h0 b2 τ) (pow_nonneg h0 _)
          (pow_nonneg hCF _)) (norm_nonneg _)
      _ = ‖eval z (map (Int.castRingHom ℂ) h)‖ * (C * (fsH ι).h z) ^ (M * (τ + (k₀ + 1))) := by ring
  refine ⟨fun s => ⟨⟨u * s, hmem s s.1.2⟩, hsmall s s.2⟩, fun s t hst => ?_⟩
  have h1 : u * (s : Ω) = u * (t : Ω) := congrArg (fun x => ((x.1 : chartLat _ _ _) : Ω)) hst
  exact Subtype.ext (Subtype.ext (mul_left_cancel₀ hu h1))
end NmSmallIntoFS
end GroundTheory.Heights₂.Heights.ForSecondHalf
