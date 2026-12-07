-- Prove2me | solution 1 for Gp91.WG.momL_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:37:30.165134+00:00
-- url     : https://prove2.me/submissions/28240ead-4e20-42e5-b17a-c4aca5e421d3

import Definitions.hex_d5.hex_88.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_TensorMomentEstimateStatement
import Definitions.hex_f6.hex_b1.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_PieriTensorDecompositionStatement
import Definitions.hex_13.hex_9d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_BesselSettingUniformConstantStatement
import Definitions.hex_c2.hex_ad.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_DiscreteSeriesUnitarySmoothBasic
import Definitions.hex_a8.hex_74.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_HaarEqSmul
import Definitions.hex_19.hex_ce.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_FamilySetupMomentClosureStatement
import Definitions.hex_08.hex_26.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_TensorWeightedBesselGapStatement
import Definitions.hex_91.hex_b2.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_FamilyFunctionalSpanDualStatement
import Definitions.hex_b4.hex_a8.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_CapelliKFiniteCoefficient
import Definitions.hex_c0.hex_6e.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_ExistsKTypeNonzeroBessel
import Definitions.hex_89.hex_b5.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_BesselSettingGapDecayStatement
import Definitions.hex_a8.hex_87.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_BesselPeriodAdjointPairStatement
import Definitions.hex_43.hex_f7.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_ExistsFamilyFunctionalsStatement
import Definitions.hex_02.hex_95.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_FamilyThroughDiscreteSeries
import Mathlib
import Definitions.hex_02.hex_49.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_FamilyFunctionalCoefficient
import Definitions.hex_99.hex_f0.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_FamilyFunctionalSpan
import Definitions.hex_d6.hex_fc.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsCoefContinuousOn
import Definitions.hex_d3.hex_f3.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_HsqNonneg
import Definitions.hex_e4.hex_2d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_N1AddEZLe
import Definitions.hex_41.hex_0b.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_BaseRepCapelliEigenDual
import Definitions.hex_53.hex_27.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_FamilySetupMomentClosure
import Definitions.hex_37.hex_86.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_FamilySetupMomentRecursion
import Definitions.hex_96.hex_7d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsDSOfIsDG
import Definitions.hex_8a.hex_2c.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_ProductMoment
import Definitions.hex_1f.hex_ba.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_WaveBallEstimateWeightedDualAlt
import Theorems.hex_f2.hex_c9.Thm_Gp91_WG_sup_norm
import Theorems.hex_d9.hex_5f.Thm_Gp91_WG_sup_meas
import Theorems.hex_5b.hex_2d.Thm_Gp91_WG_suppliedData_existsW
import Theorems.hex_f0.hex_8e.Thm_Gp91_WG_coef_norm_finite_and_zeroW
import Theorems.hex_78.hex_c2.Thm_Gp91_WG_exists_tauL
import Theorems.hex_6e.hex_2f.Thm_Gp91_WG_tau_boundL
import Theorems.hex_a8.hex_37.Thm_Gp91_WG_supplied_pieriL
import Theorems.hex_55.hex_be.Thm_CCRuleCW_apO_cons
import Theorems.hex_43.hex_a7.Thm_CCRuleCW_apO_nil
import Theorems.hex_23.hex_dc.Thm_CCRuleCW_main
import Theorems.hex_26.hex_bd.Thm_CompanionTheory_WaveGrid_BallW_coef_norm_finite_and_zeroW
import Theorems.hex_27.hex_c2.Thm_CompanionTheory_WaveGrid_BallW_suppliedData_existsW
import Theorems.hex_0c.hex_c7.Thm_CompanionTheory_WaveGrid_Ball_sup_meas
import Theorems.hex_1b.hex_21.Thm_CompanionTheory_WaveGrid_Ball_sup_norm
import Theorems.hex_c9.hex_1c.Thm_CompanionTheory_WaveGrid_MomL_ew_sum_le
import Theorems.hex_8e.hex_3b.Thm_CompanionTheory_WaveGrid_MomL_fixes_wedge
import Theorems.hex_2b.hex_f2.Thm_CompanionTheory_WaveGrid_MomL_herm_wedge
import Theorems.hex_48.hex_ef.Thm_CompanionTheory_WaveGrid_MomL_length_wedge
import Theorems.hex_be.hex_22.Thm_CompanionTheory_WaveGrid_MomL_meas_mnr
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_39.hex_0a.Thm_Formalism_FourierDecayAlt_P5_pr_add_fst
import Theorems.hex_fc.hex_b0.Thm_Formalism_FourierDecayAlt_P5_pr_add_snd
import Theorems.hex_8d.hex_2d.Thm_Formalism_FourierDecayAlt_P5_pr_alg_fst
import Theorems.hex_ad.hex_f7.Thm_Formalism_FourierDecayAlt_P5_pr_alg_snd
import Theorems.hex_a6.hex_6c.Thm_Formalism_FourierDecayAlt_P5_pr_mul_fst
import Theorems.hex_be.hex_21.Thm_Formalism_FourierDecayAlt_P5_pr_mul_snd
import Theorems.hex_fd.hex_e9.Thm_Formalism_FourierDecayAlt_P5_pr_one_fst
import Theorems.hex_d0.hex_7b.Thm_Formalism_FourierDecayAlt_P5_pr_one_snd
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_3b.hex_42.Thm_Formalism_FourierDecayAlt_P_A6x7_Hess_main
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_1c.hex_2f.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_main
import Theorems.hex_08.hex_11.Thm_Formalism_FourierDecayAlt_P_A6x7_Osc_main
import Theorems.hex_0c.hex_46.Thm_Formalism_FourierDecayAlt_P_A6x7_admitted_main
import Theorems.hex_18.hex_04.Thm_Formalism_FourierDecayAlt_P_A6x8_Near_mul
import Theorems.hex_10.hex_1d.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_mul
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_1c.hex_cd.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Hsq
import Theorems.hex_78.hex_53.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_zero
import Theorems.hex_71.hex_c8.Thm_Formalism_FourierDecayAlt_P_CutBP_Ew_csmul
import Theorems.hex_fb.hex_73.Thm_Formalism_FourierDecayAlt_P_CutBP_norm_sq_const_smul
import Theorems.hex_1c.hex_03.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_main
import Theorems.hex_1d.hex_02.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_Crit_main
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_df.hex_a2.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mul
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_28.hex_b6.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_mul
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_b6.hex_46.Thm_Formalism_FourierDecayAlt_P_LieListProducts_hsum
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_a3.hex_12.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_const_mul
import Theorems.hex_f8.hex_5f.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_mul
import Theorems.hex_63.hex_71.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_succ
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_a3.hex_4e.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_mul
import Theorems.hex_a3.hex_a6.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_mul
import Theorems.hex_bb.hex_3b.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_mul
import Theorems.hex_d0.hex_b6.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_zero
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_c1.hex_05.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_const_mul
import Theorems.hex_4d.hex_be.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_mul
import Theorems.hex_6b.hex_ce.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_succ
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_4f.hex_f2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_mul
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_c8.hex_9c.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_mul
import Theorems.hex_c5.hex_9e.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul
import Theorems.hex_44.hex_c5.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul
import Theorems.hex_06.hex_4c.Thm_Formalism_FourierDecayAlt_P_PBJ_Asm_main
import Theorems.hex_3c.hex_70.Thm_Formalism_FourierDecayAlt_P_ProductIntervalFrames_main
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_5b.hex_a9.Thm_Formalism_FourierDecayAlt_P_Qx4_Hh
import Theorems.hex_42.hex_7e.Thm_Formalism_FourierDecayAlt_P_Qx5_Rep_mul
import Theorems.hex_35.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_mul
import Theorems.hex_35.hex_17.Thm_Formalism_FourierDecayAlt_P_Qx7_Hh
import Theorems.hex_3b.hex_f0.Thm_Formalism_FourierDecayAlt_P_Qx7_LD_mul
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_97.hex_a9.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_zero
import Theorems.hex_ab.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_zero
import Theorems.hex_e7.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_zero
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_d6.hex_6c.Thm_Formalism_FourierDecayAlt_P_S3x2_coe_phi
import Theorems.hex_05.hex_6c.Thm_Formalism_FourierDecayAlt_P_S3x3_block11_levi_embedding
import Theorems.hex_a1.hex_4b.Thm_Formalism_FourierDecayAlt_P_S3x3_block11_levi_embedding_mul
import Theorems.hex_0c.hex_25.Thm_Formalism_FourierDecayAlt_P_S3x3_block11_map
import Theorems.hex_a7.hex_ba.Thm_Formalism_FourierDecayAlt_P_S3x3_block11_mul_levi_embedding
import Theorems.hex_f4.hex_7a.Thm_Formalism_FourierDecayAlt_P_S3x3_block12_levi_embedding
import Theorems.hex_cf.hex_3f.Thm_Formalism_FourierDecayAlt_P_S3x3_block12_levi_embedding_mul
import Theorems.hex_57.hex_92.Thm_Formalism_FourierDecayAlt_P_S3x3_block12_map
import Theorems.hex_69.hex_5c.Thm_Formalism_FourierDecayAlt_P_S3x3_block12_mul_levi_embedding
import Theorems.hex_ce.hex_ff.Thm_Formalism_FourierDecayAlt_P_S3x3_block13_levi_embedding
import Theorems.hex_16.hex_fb.Thm_Formalism_FourierDecayAlt_P_S3x3_block13_levi_embedding_mul
import Theorems.hex_35.hex_ab.Thm_Formalism_FourierDecayAlt_P_S3x3_block13_map
import Theorems.hex_88.hex_3e.Thm_Formalism_FourierDecayAlt_P_S3x3_block13_mul_levi_embedding
import Theorems.hex_32.hex_cb.Thm_Formalism_FourierDecayAlt_P_S3x3_block21_levi_embedding
import Theorems.hex_25.hex_9d.Thm_Formalism_FourierDecayAlt_P_S3x3_block21_levi_embedding_mul
import Theorems.hex_14.hex_77.Thm_Formalism_FourierDecayAlt_P_S3x3_block21_map
import Theorems.hex_1f.hex_f2.Thm_Formalism_FourierDecayAlt_P_S3x3_block21_mul_levi_embedding
import Theorems.hex_fa.hex_2b.Thm_Formalism_FourierDecayAlt_P_S3x3_block22_levi_embedding
import Theorems.hex_e8.hex_47.Thm_Formalism_FourierDecayAlt_P_S3x3_block22_levi_embedding_mul
import Theorems.hex_b9.hex_4b.Thm_Formalism_FourierDecayAlt_P_S3x3_block22_map
import Theorems.hex_c1.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x3_block22_mul_levi_embedding
import Theorems.hex_59.hex_24.Thm_Formalism_FourierDecayAlt_P_S3x3_block23_levi_embedding
import Theorems.hex_b4.hex_ec.Thm_Formalism_FourierDecayAlt_P_S3x3_block23_levi_embedding_mul
import Theorems.hex_d7.hex_be.Thm_Formalism_FourierDecayAlt_P_S3x3_block23_map
import Theorems.hex_26.hex_71.Thm_Formalism_FourierDecayAlt_P_S3x3_block23_mul_levi_embedding
import Theorems.hex_7a.hex_5d.Thm_Formalism_FourierDecayAlt_P_S3x3_block31_levi_embedding
import Theorems.hex_35.hex_15.Thm_Formalism_FourierDecayAlt_P_S3x3_block31_levi_embedding_mul
import Theorems.hex_75.hex_e4.Thm_Formalism_FourierDecayAlt_P_S3x3_block31_map
import Theorems.hex_f7.hex_12.Thm_Formalism_FourierDecayAlt_P_S3x3_block31_mul_levi_embedding
import Theorems.hex_ef.hex_48.Thm_Formalism_FourierDecayAlt_P_S3x3_block32_levi_embedding
import Theorems.hex_f4.hex_80.Thm_Formalism_FourierDecayAlt_P_S3x3_block32_levi_embedding_mul
import Theorems.hex_20.hex_4c.Thm_Formalism_FourierDecayAlt_P_S3x3_block32_map
import Theorems.hex_dd.hex_64.Thm_Formalism_FourierDecayAlt_P_S3x3_block32_mul_levi_embedding
import Theorems.hex_23.hex_ad.Thm_Formalism_FourierDecayAlt_P_S3x3_block33_levi_embedding
import Theorems.hex_f4.hex_4b.Thm_Formalism_FourierDecayAlt_P_S3x3_block33_levi_embedding_mul
import Theorems.hex_0f.hex_d6.Thm_Formalism_FourierDecayAlt_P_S3x3_block33_map
import Theorems.hex_93.hex_2c.Thm_Formalism_FourierDecayAlt_P_S3x3_block33_mul_levi_embedding
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
import Theorems.hex_e3.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x8_key
import Theorems.hex_ae.hex_8a.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_pe_val
import Theorems.hex_42.hex_b6.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_ps_val
import Theorems.hex_96.hex_47.Thm_Formalism_FourierDecayAlt_P_SingleEntryHermitianProducts_hX
import Theorems.hex_8b.hex_24.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_RE_rearr_apply
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_66.hex_39.Thm_Formalism_FourierDecayAlt_P_TBBx4_ew_nonneg
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_be.hex_ea.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_mul
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_9e.hex_1e.Thm_Formalism_FourierDecayAlt_Q_Adapted_main
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_b1.hex_bf.Thm_Formalism_FourierDecayAlt_Q_RttLevelZero_main
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_3c.hex_32.Thm_GlobalTheory_FamilyDegreeRatio_degree_ratios
import Theorems.hex_0d.hex_01.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DecreasingNodeGaps_param_cloud
import Theorems.hex_ab.hex_ab.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DecreasingNodeGaps_param_node
import Theorems.hex_06.hex_c1.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DecreasingNodeGaps_sign_cloud
import Theorems.hex_a3.hex_82.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DecreasingNodeGaps_sign_node
import Theorems.hex_fc.hex_11.Thm_GlobalTheory_KapBes_main
import Theorems.hex_82.hex_09.Thm_GlobalTheory_NumFam_num_fam
import Theorems.hex_87.hex_ae.Thm_GlobalTheory_RawTens_lm_coe
import Theorems.hex_77.hex_cd.Thm_GlobalTheory_SmMapAct_SemiBd_mul
import Theorems.hex_cc.hex_17.Thm_GlobalTheory_SupMeas_sup_meas
import Theorems.hex_54.hex_c1.Thm_GlobalTheory_SuppliedNorm_sup_norm
import Theorems.hex_88.hex_84.Thm_GlobalTheory_SuppliedPieri_n1_add_eZ_le
import Theorems.hex_b3.hex_d6.Thm_GlobalTheory_TopNum_top_num
import Theorems.hex_ba.hex_95.Thm_Gp91_GlobalTheory_KapBes_main
import Theorems.hex_54.hex_29.Thm_Gp91_GlobalTheory_RawTens_lm_coe
import Theorems.hex_df.hex_e9.Thm_Gp91_GlobalTheory_SmMapAct_SemiBd_mul
import Theorems.hex_78.hex_dc.Thm_Gp91_GlobalTheory_SupMeas_sup_meas
import Theorems.hex_19.hex_11.Thm_Gp91_GlobalTheory_SuppliedNorm_sup_norm
import Theorems.hex_9e.hex_83.Thm_Gp91_GlobalTheory_SuppliedPieri_n1_add_eZ_le
import Theorems.hex_74.hex_6e.Thm_NFOne_sg_val
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_8d.hex_d6.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_fst__c1fc473b1221
import Theorems.hex_bd.hex_29.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_snd__1d131e24d74e
import Theorems.hex_00.hex_86.Thm_PI_QmLemDWork_main
import Theorems.hex_01.hex_de.Thm_PI_QmSandwichWork_main
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_19.hex_3e.Thm_PI_QnWCellW_main
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
import Theorems.hex_9e.hex_0e.Thm_PI_UnitaryCorollaryDerivatives_CRH_main
import Theorems.hex_a2.hex_81.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_e_e
import Theorems.hex_a2.hex_66.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_e_es
import Theorems.hex_61.hex_dd.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_e_l
import Theorems.hex_8f.hex_2e.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_es_e
import Theorems.hex_fb.hex_02.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_es_es
import Theorems.hex_8f.hex_49.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_es_l
import Theorems.hex_f3.hex_4e.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_l_e
import Theorems.hex_53.hex_b9.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_d_l_es
import Theorems.hex_ed.hex_e4.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_lift_last
import Theorems.hex_54.hex_47.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_lift_mp
import Theorems.hex_eb.hex_9e.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_lift_zero_pos
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CCRuleCW.apO_cons
attribute [local simp] CCRuleCW.apO_nil
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] Formalism.FourierDecayAlt.P.S3x2.coe_phi
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block11_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block11_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block11_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block11_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block12_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block12_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block12_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block12_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block13_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block13_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block13_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block13_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block21_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block21_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block21_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block21_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block22_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block22_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block22_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block22_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block23_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block23_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block23_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block23_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block31_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block31_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block31_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block31_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block32_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block32_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block32_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block32_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block33_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block33_levi_embedding_mul
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block33_map
attribute [local simp] Formalism.FourierDecayAlt.P.S3x3.block33_mul_levi_embedding
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cl
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_lc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_ll
attribute [local simp] Formalism.FourierDecayAlt.P.SignAntidiagonal.pe_val
attribute [local simp] Formalism.FourierDecayAlt.P.SignAntidiagonal.ps_val
attribute [local simp] Formalism.FourierDecayAlt.P.StabilizerDisintegration.RE.rearr_apply
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_add_fst
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_add_snd
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_alg_fst
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_alg_snd
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_mul_fst
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_mul_snd
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_one_fst
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_one_snd
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.DecreasingNodeGaps.param_cloud
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.DecreasingNodeGaps.param_node
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.DecreasingNodeGaps.sign_cloud
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.DecreasingNodeGaps.sign_node
attribute [local simp] GlobalTheory.RawTens.lm_coe
attribute [local simp] Gp91.GlobalTheory.RawTens.lm_coe
attribute [local simp] NFOne.sg_val
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] P2M_Formalism_FourierDecayAlt_P5_mkPair_fst__c1fc473b1221
attribute [local simp] P2M_Formalism_FourierDecayAlt_P5_mkPair_snd__1d131e24d74e
attribute [local simp] PI.QnWCellW.cN_val
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_e_e
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_e_es
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_e_l
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_es_e
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_es_es
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_es_l
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_l_e
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.FormulaFAux.d_l_es
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.StepA.lift_last
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.StepA.lift_mp
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.StepA.lift_zero_pos
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open GlobalTheory BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open CompanionTheory.WaveGrid CompanionTheory.WaveGrid.BallW
open CompanionTheory.WaveGrid.MomL (fvL mnr momL SupL fixes_wedge herm_wedge length_wedge meas_mnr ew_sum_le)
open scoped InnerProductSpace ENNReal
noncomputable section
open Gp91 Gp91.WG
namespace Gp91.WG
theorem _root_.solution (H : HypsG) (C : ℝ) (hC : 0 ≤ C) (P : M.Par) (Wp Wq : Type) [NormedAddCommGroup Wp]
    [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp]
    [FiniteDimensional ℂ Wq] (p : KB.Pl P Wp Wq) (lam : Fin (2 * P.r + P.k + 1) → ℝ) (b bv ga h : ℝ) (q0 a : ℕ)
    (R0 : Rep P.k P.r) (f : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (j : ℕ) (hj : j ≤ P.r)
    (hN : Num P.k P.r lam P.u b bv ga h q0) (hN' : Num P.k P.r lam P.u' b bv ga h q0)
    (hT : P.T ≤ b ^ (C * ((2 * P.r + 2 : ℕ) : ℝ))) (hT' : P.T' ≤ b ^ (C * ((2 * P.r + 2 : ℕ) : ℝ)))
    (hq : (P.r + 1) * a + (P.r + 1) * (P.r + 2) ≤ q0)
    (hDS : R0.IsDG (PI.BesselPeriodGGP.eps48 P.k P.r) lam)
    (hf : BallW.CoefOf R0 f) :
    momL p f hj a ≤ ENNReal.ofReal (b ^ ((C + 12) * ((2 * P.r + 2 : ℕ) : ℝ) ^ 2 * a)) * TBB.jN2 p f := by
  classical
  obtain ⟨⟨hbv, hbv', hn', -, -⟩, -⟩ := GlobalTheory.NumFam.num_fam _ _ _ _ _ _ _ _ _ hN
  have hb : 2 ≤ b := by linarith
  have h00 : n1 (0 : Fin (2 * P.r + P.k + 1) → ℤ) ≤ q0 := by simp [n1]
  have hDS0 : R0.IsDG (PI.BesselPeriodGGP.eps48 P.k P.r) (fun s => lam s + ((0 : Fin (2 * P.r + P.k + 1) → ℤ) s : ℝ)) := by
    simpa using hDS
  obtain ⟨-, -, hz⟩ := coef_norm_finite_and_zeroW H P Wp Wq p lam b bv ga h q0 R0 f 0 h00 hN hDS0 hf
  by_cases h0 : TBB.jN2 p f = 0
  · refine le_trans (le_of_eq ?_) bot_le
    refine (lintegral_congr fun c => ?_).trans lintegral_zero
    have e := ew_sum_le p f (∅ : Finset Unit) (fun _ => f) (fun _ => 0) 1 (TBB.bigPt P.r c)
      (fun h1 h2 => by rw [hz h0 c h1 h2]; simp)
    simp only [norm_one, one_pow, one_mul, Finset.sum_empty, mul_zero] at e
    exact ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) e)
  obtain ⟨R, l, l', dg, s, J, tau₀, t, ht, hJ, hS⟩ :=
    suppliedData_existsW H P Wp Wq p lam b bv ga h q0 R0 f 0 h00 hN hDS0 hf h0
  obtain ⟨tau, hSL⟩ := exists_tauL H P Wp Wq p lam b bv ga h q0 R l l' dg s J tau₀ hN hS j hj
  obtain ⟨c₀, hc₀, key⟩ := sup_norm H P Wp Wq p lam b bv ga h q0 R l l' dg s J tau₀ hN hS
  have hdeg := GlobalTheory.FamilyDegreeRatio.degree_ratios P.k P.r lam P.u b bv ga h q0 hN
  have hM := sup_meas H P Wp Wq p lam b bv ga h q0 R l l' dg s J tau₀ hN hS
  have hH := GlobalTheory.TopNum.top_num P.r P.T P.T' b C hC hb hT hT'
  set S := powersetCard (j + 1) (univ : Finset (Fin (2 * P.r + P.k + 1))) with hSd
  set Hh : ℝ := Real.sqrt (Hsq P.r P.T b * Hsq P.r P.T' b) ^ (P.r + 1) with hHh
  set X : ℝ := b ^ (P.r + 1) with hX
  have hX1 : 1 ≤ X := one_le_pow₀ (by linarith)
  have hH0 : 0 ≤ Hh := by positivity
  have hnj : ((2 * P.r + P.k + 1 : ℝ)) ^ (j + 1) ≤ X :=
    (pow_le_pow_left₀ (by positivity) hn' _).trans (pow_le_pow_right₀ (by linarith) (by omega))
  have hcard : (S.card : ℝ) ≤ X := by
    refine le_trans ?_ hnj
    rw [hSd, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast Nat.choose_le_pow _ _
  have main : ∀ (a : ℕ) (ν : Fin (2 * P.r + P.k + 1) → ℤ), n1 ν + (P.r + 1) * a + (P.r + 1) * (P.r + 2) ≤ q0 →
      momL p (J ν) hj a ≤ ENNReal.ofReal ((X ^ 3 * Hh ^ 2) ^ a) * TBB.jN2 p (J ν) := by
    intro a
    induction a with
    | zero =>
      intro ν _
      simp [momL, TBB.jN2]
    | succ a ih =>
      intro ν hν
      have hν1 : n1 ν + (P.r + 1) * (P.r + 2) ≤ q0 := by nlinarith
      have hν0 : n1 ν ≤ q0 := by omega
      have hI : ∀ I ∈ S, n1 (ν + eZ I) + (P.r + 1) * a + (P.r + 1) * (P.r + 2) ≤ q0 := fun I hI => by
        have h1 := GlobalTheory.SuppliedPieri.n1_add_eZ_le ν I
        rw [(mem_powersetCard.1 hI).2] at h1
        nlinarith
      have hτ : ∀ I ∈ S, ‖tau ν I‖ ≤ Hh := fun I hI =>
        tau_boundL H P Wp Wq p lam b bv ga h q0 R l l' dg s J tau₀ hN hN' hS j hj tau hSL ν hν1 I
          (mem_powersetCard.1 hI).2
      have hsum : ∑ I ∈ S, ‖tau ν I‖ ≤ X * Hh :=
        (Finset.sum_le_card_nsmul _ _ _ hτ).trans (by rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcard hH0)
      have hterm : ∀ I ∈ S, ENNReal.ofReal ‖tau ν I‖ * momL p (J (ν + eZ I)) hj a ≤
          ENNReal.ofReal ‖tau ν I‖ * (ENNReal.ofReal ((X ^ 3 * Hh ^ 2) ^ a * X) * TBB.jN2 p (J ν)) := by
        intro I hIS
        rcases key ν hν0 with ⟨hJ0, -, -⟩ | ⟨-, -, -, -, he⟩
        · rw [hSL.tau_zero ν I (Or.inl hJ0)]
          simp
        refine mul_le_mul' le_rfl ((ih _ (hI I hIS)).trans ?_)
        rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
        refine mul_le_mul' le_rfl ?_
        rcases key _ (show n1 (ν + eZ I) ≤ q0 by have := hI I hIS; omega) with ⟨-, hz', -⟩ | ⟨-, -, -, -, he'⟩
        · rw [hz']; exact zero_le
        rw [he, he', ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        obtain ⟨hpos, hrat, -⟩ := hdeg ν hν0
        have e1 := hrat I
        rw [(mem_powersetCard.1 hIS).2] at e1
        have e3 := e1.trans (mul_le_mul_of_nonneg_right hnj hpos.le)
        calc _ ≤ c₀ * (_ * _) := mul_le_mul_of_nonneg_left e3 hc₀.le
          _ = _ := by ring
      have hpt : ∀ c : Fin (P.r + 1) → ℂ, ENNReal.ofReal (‖mnr hj (TBB.bigPt P.r c)‖ ^ (2 * (a + 1)) *
            TBB.Ew p (fun _ => 1) (J ν) (P.r + 1) [] (TBB.bigPt P.r c)) ≤
          ENNReal.ofReal (X * Hh) * ∑ I ∈ S, ENNReal.ofReal ‖tau ν I‖ *
            ENNReal.ofReal (‖mnr hj (TBB.bigPt P.r c)‖ ^ (2 * a) *
              TBB.Ew p (fun _ => 1) (J (ν + eZ I)) (P.r + 1) [] (TBB.bigPt P.r c)) := by
        intro c
        have e := ew_sum_le p (J ν) S (fun I => J (ν + eZ I)) (tau ν) (mnr hj (TBB.bigPt P.r c)) (TBB.bigPt P.r c)
          (supplied_pieriL H P Wp Wq p lam b bv ga h q0 R l l' dg s J tau₀ hN hS j hj tau hSL ν hν1 c)
        have hnn : ∀ I ∈ S, 0 ≤ ‖tau ν I‖ * (‖mnr hj (TBB.bigPt P.r c)‖ ^ (2 * a) *
            TBB.Ew p (fun _ => 1) (J (ν + eZ I)) (P.r + 1) [] (TBB.bigPt P.r c)) := fun I _ =>
          mul_nonneg (norm_nonneg _) (mul_nonneg (by positivity) (Formalism.FourierDecayAlt.P.TBBx4.ew_nonneg p _ _))
        rw [← Finset.sum_congr rfl fun I _ => ENNReal.ofReal_mul (norm_nonneg (tau ν I)),
          ← ENNReal.ofReal_sum_of_nonneg hnn, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have e2 := mul_le_mul_of_nonneg_left e (show 0 ≤ ‖mnr hj (TBB.bigPt P.r c)‖ ^ (2 * a) by positivity)
        calc _ = ‖mnr hj (TBB.bigPt P.r c)‖ ^ (2 * a) * (‖mnr hj (TBB.bigPt P.r c)‖ ^ 2 *
              TBB.Ew p (fun _ => 1) (J ν) (P.r + 1) [] (TBB.bigPt P.r c)) := by ring
          _ ≤ _ := e2
          _ = (∑ I ∈ S, ‖tau ν I‖) * ∑ I ∈ S, ‖tau ν I‖ * (‖mnr hj (TBB.bigPt P.r c)‖ ^ (2 * a) *
              TBB.Ew p (fun _ => 1) (J (ν + eZ I)) (P.r + 1) [] (TBB.bigPt P.r c)) := by
            rw [mul_left_comm, Finset.mul_sum]
            congr 1
            exact Finset.sum_congr rfl fun I _ => by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hsum (Finset.sum_nonneg hnn)
      have hmeas : ∀ I, AEMeasurable fun c : Fin (P.r + 1) → ℂ => ENNReal.ofReal (‖mnr hj (TBB.bigPt P.r c)‖ ^ (2 * a) *
          TBB.Ew p (fun _ => 1) (J (ν + eZ I)) (P.r + 1) [] (TBB.bigPt P.r c)) := fun I => by
        have e : (fun c : Fin (P.r + 1) → ℂ => ENNReal.ofReal (‖mnr hj (TBB.bigPt P.r c)‖ ^ (2 * a) *
            TBB.Ew p (fun _ => 1) (J (ν + eZ I)) (P.r + 1) [] (TBB.bigPt P.r c))) = fun c =>
            ENNReal.ofReal (‖mnr hj (TBB.bigPt P.r c)‖ ^ (2 * a)) *
              ENNReal.ofReal (TBB.Ew p (fun _ => 1) (J (ν + eZ I)) (P.r + 1) [] (TBB.bigPt P.r c)) :=
          funext fun c => ENNReal.ofReal_mul (by positivity)
        rw [e]
        exact (((meas_mnr hj).norm.pow_const _).ennreal_ofReal.aemeasurable).mul (hM _)
      calc momL p (J ν) hj (a + 1) ≤ _ := lintegral_mono hpt
        _ = ENNReal.ofReal (X * Hh) * ∑ I ∈ S, ENNReal.ofReal ‖tau ν I‖ * momL p (J (ν + eZ I)) hj a := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum' _ fun I _ => (hmeas I).const_mul _]
          congr 1
          exact Finset.sum_congr rfl fun I _ => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (X * Hh) * (ENNReal.ofReal (X * Hh) *
            (ENNReal.ofReal ((X ^ 3 * Hh ^ 2) ^ a * X) * TBB.jN2 p (J ν))) := by
          refine mul_le_mul' le_rfl ((Finset.sum_le_sum hterm).trans ?_)
          rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun I _ => norm_nonneg _)]
          exact mul_le_mul' (ENNReal.ofReal_le_ofReal hsum) le_rfl
        _ = _ := by
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          ring
  have hm := main a 0 (by simpa [n1] using hq)
  have ht2 : ENNReal.ofReal (‖(t : ℂ)‖ ^ 2) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact pow_pos (norm_pos_iff.2 (Complex.ofReal_ne_zero.2 ht.ne')) 2
  have e1 : momL p (J 0) hj a = ENNReal.ofReal (‖(t : ℂ)‖ ^ 2) * momL p f hj a := by
    rw [hJ]
    unfold momL
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun c => ?_
    rw [Formalism.FourierDecayAlt.P.CutBP.Ew_csmul, ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    ring
  rw [e1, hJ, Formalism.FourierDecayAlt.P.CutBP.norm_sq_const_smul, mul_left_comm] at hm
  refine ((ENNReal.mul_le_mul_iff_right ht2 ENNReal.ofReal_ne_top).1 hm).trans
    (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
  have hb0 : 0 < b := by linarith
  rw [Real.rpow_mul hb0.le, Real.rpow_natCast]
  refine pow_le_pow_left₀ (by positivity) ?_ a
  have hm' : ((2 * P.r + 2 : ℕ) : ℝ) = 2 * ((P.r + 1 : ℕ) : ℝ) := by push_cast; ring
  have hr1 : (1 : ℝ) ≤ ((P.r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 _
  have e2 : Hh ≤ b ^ ((C + 10) * ((2 * P.r + 2 : ℕ) : ℝ) * ((P.r + 1 : ℕ) : ℝ)) := by
    rw [Real.rpow_mul hb0.le, Real.rpow_natCast]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hH _
  have e3 : X = b ^ ((P.r + 1 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
  calc X ^ 3 * Hh ^ 2 ≤ (b ^ ((P.r + 1 : ℕ) : ℝ)) ^ 3 *
        (b ^ ((C + 10) * ((2 * P.r + 2 : ℕ) : ℝ) * ((P.r + 1 : ℕ) : ℝ))) ^ 2 := by
        rw [← e3]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hH0 e2 2) (by positivity)
    _ = b ^ (((P.r + 1 : ℕ) : ℝ) * 3 + (C + 10) * ((2 * P.r + 2 : ℕ) : ℝ) * ((P.r + 1 : ℕ) : ℝ) * 2) := by
        rw [Real.rpow_add hb0, Real.rpow_mul hb0.le _ 3, Real.rpow_mul hb0.le _ 2]
        norm_cast
    _ ≤ _ := by
        refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
        rw [hm']
        nlinarith
end Gp91.WG
