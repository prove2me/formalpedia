-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Conj.m2Model_of_m2Curve
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T22:26:51.750755+00:00
-- url     : https://prove2.me/submissions/46227f7f-a976-4b9b-9de7-fe205845c832

import Mathlib
import Definitions.hex_ed.hex_d5.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CurveSemiAbelianConjecture
import Definitions.hex_81.hex_15.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_SeparableFormGroupElementFixesUniquePositiveLine
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_5a.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FunctionFieldModelExistsStatement
import Definitions.hex_57.hex_95.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CurveThroughCoordinatesStatement
import Definitions.hex_d0.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CurveLieEigenDecompositionStatement
import Definitions.hex_00.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NefThresholdGapConditionStatement
import Definitions.hex_99.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FunctionFieldDegreeEqStatement
import Definitions.hex_0e.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CurveLieLatticeDegreeStatement
import Definitions.hex_48.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FunctionFieldCurveExistsStatement
import Definitions.hex_7a.hex_51.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CurveLatticeDegreeFormulaStatement
import Definitions.hex_59.hex_99.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CurveDegreeUniqueStatement
import Definitions.hex_65.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SplitCharactersUnramifiedStatement
import Definitions.hex_cf.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEigenVectorBundle
import Definitions.hex_03.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenspaceDecompositionInternalStatement
import Definitions.hex_82.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieOmegaLatticeVectorBundleStatement
import Definitions.hex_fa.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteProjectiveStatement
import Definitions.hex_cd.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeStableUnderAction
import Definitions.hex_f5.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsUnitIffUnitAt
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_f8.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueAct
import Definitions.hex_ce.hex_83.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_M2ModelOfCurveBound
import Theorems.hex_4d.hex_73.Thm_GlobalTheory_CompanionTheory_Ar_Conj_ModelNefness_unitAt_int_of_fibre
import Theorems.hex_c9.hex_77.Thm_GlobalTheory_CompanionTheory_Ar_Conj_ModelNefness_charZero_of_isArithVar
import Theorems.hex_c6.hex_a0.Thm_GlobalTheory_CompanionTheory_Ar_Conj_ModelNefness_flag_at
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_81.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_one
import Theorems.hex_b9.hex_59.Thm_GlobalTheory_CompanionTheory_Ar_GeoDeg_IsRho_injective
import Theorems.hex_d6.hex_0c.Thm_GlobalTheory_CompanionTheory_Ar_HodgeForm_conj
import Theorems.hex_24.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_HodgeIP_conj
import Theorems.hex_4e.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_add
import Theorems.hex_05.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_add
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_79.hex_3c.Thm_GlobalTheory_CompanionTheory_Ar_Small_GenFrame_rdHom_apply
import Theorems.hex_f1.hex_ad.Thm_GlobalTheory_CompanionTheory_Ar_Small_labelFin_val
import Theorems.hex_36.hex_a2.Thm_GlobalTheory_CompanionTheory_Ar_ValHom_exists_valAt_hom
import Theorems.hex_b4.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_lieModel_exists
import Theorems.hex_4c.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_lieModel_exists_unique_act
import Theorems.hex_2b.hex_e8.Thm_GlobalTheory_CompanionTheory_Relay_curve_through_coordinates
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_18.hex_9e.Thm_GlobalTheory_T_curve_degree_unique
import Theorems.hex_76.hex_9d.Thm_GlobalTheory_T_curve_lattice_degree_formula
import Theorems.hex_65.hex_ce.Thm_GlobalTheory_T_curve_through_coordinates
import Theorems.hex_cd.hex_8a.Thm_GlobalTheory_T_function_field_curve_exists
import Theorems.hex_8f.hex_36.Thm_GlobalTheory_T_function_field_degree_eq
import Theorems.hex_76.hex_b6.Thm_GlobalTheory_T_function_field_model_exists
import Theorems.hex_04.hex_41.Thm_GlobalTheory_T_lie_model_finite_projective
import Theorems.hex_3d.hex_5a.Thm_GlobalTheory_T_nef_threshold_gap_condition
import Theorems.hex_87.hex_fc.Thm_GlobalTheory_T_split_characters_unramified
import Theorems.hex_71.hex_88.Thm_GroundTheory_Arith_Iwasawa_IsDistinguished_mul
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul
import Theorems.hex_7a.hex_30.Thm_GroundTheory_Arith_Toric_LowerBound_pow
import Theorems.hex_3a.hex_d8.Thm_GroundTheory_Automorphic_HermitianForm_equivOfIsometry_apply
import Theorems.hex_52.hex_ac.Thm_GroundTheory_Automorphic_HermitianForm_restrict_apply
import Theorems.hex_79.hex_78.Thm_GroundTheory_Automorphic_IsCongr_symm
import Theorems.hex_fd.hex_c2.Thm_GroundTheory_Automorphic_LocCongr_symm
import Theorems.hex_e3.hex_2c.Thm_GroundTheory_Automorphic_SqNorm_mul
import Theorems.hex_e4.hex_42.Thm_GroundTheory_Automorphic_SqNorm_symm
import Theorems.hex_bc.hex_05.Thm_GroundTheory_Automorphic_conj_conj
import Theorems.hex_a0.hex_42.Thm_GroundTheory_Automorphic_finiteAdeleUnitaryEquiv_apply
import Theorems.hex_76.hex_44.Thm_GroundTheory_Automorphic_matrixCoords_zero
import Theorems.hex_78.hex_8f.Thm_GroundTheory_Automorphic_unitaryPiEquiv_apply
import Theorems.hex_61.hex_3c.Thm_GroundTheory_FunctionField_Pic_deg_mk
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
import Theorems.hex_f0.hex_d0.Thm_GroundTheory_Global_AdeleBaseChange_finiteAdeleMap_apply
import Theorems.hex_0e.hex_83.Thm_GroundTheory_Global_AdeleBaseChange_finiteTensorHomeomorph_apply
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_7b.hex_4e.Thm_GroundTheory_Global_IdeleGroup_coe_smul_sIdeles
import Theorems.hex_c7.hex_30.Thm_GroundTheory_Global_IdeleGroup_coe_standardOpenSubgroupEquiv_symm_apply
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_32.hex_dd.Thm_GroundTheory_Global_IdeleGroup_finiteProj_infiniteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_7d.hex_23.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_finiteEmbedding
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_f4.hex_50.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_fst
import Theorems.hex_00.hex_61.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_snd
import Theorems.hex_cb.hex_5c.Thm_GroundTheory_Global_InfinitePlace_infiniteAdeleRingMap_apply
import Theorems.hex_de.hex_95.Thm_GroundTheory_Global_InfinitePlace_piPlacesOverEquiv_apply
import Theorems.hex_3f.hex_a2.Thm_GroundTheory_Global_InfinitePlace_tensorInfiniteAdeleRingHomeomorph_apply
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_c6.hex_ff.Thm_GroundTheory_Global_SemiLocal_tensorHomeomorph_apply
import Theorems.hex_18.hex_8f.Thm_GroundTheory_Global_coe_decomposition_smul_integerUnits
import Theorems.hex_f5.hex_64.Thm_GroundTheory_Global_coe_decomposition_smul_integers
import Theorems.hex_28.hex_70.Thm_GroundTheory_Global_coe_decomposition_smul_units
import Theorems.hex_17.hex_07.Thm_GroundTheory_Global_coe_integerEquivAdicCompletionIntegers
import Theorems.hex_36.hex_50.Thm_GroundTheory_Global_coe_integerUnitsAddEquiv
import Theorems.hex_bc.hex_8f.Thm_GroundTheory_Global_coeff_permOfFun
import Theorems.hex_10.hex_a7.Thm_GroundTheory_Global_cycSub_apply
import Theorems.hex_b1.hex_46.Thm_GroundTheory_Global_decompositionMulEquiv_apply
import Theorems.hex_d9.hex_97.Thm_GroundTheory_Global_ideleClassEquiv_ideleClassMap
import Theorems.hex_91.hex_d9.Thm_GroundTheory_Global_ideleClassEquiv_mk
import Theorems.hex_f8.hex_99.Thm_GroundTheory_Global_ideleClassEquiv_refl
import Theorems.hex_22.hex_ce.Thm_GroundTheory_Global_ideleClassMap_mk
import Theorems.hex_2c.hex_7d.Thm_GroundTheory_Global_ideleClassNorm_ideleClassEquiv
import Theorems.hex_35.hex_84.Thm_GroundTheory_Global_ideleClassNorm_mk
import Theorems.hex_8b.hex_8c.Thm_GroundTheory_Global_ideleClassNorm_smul
import Theorems.hex_5b.hex_a7.Thm_GroundTheory_Global_ideleEquiv_ideleEmbedding
import Theorems.hex_50.hex_db.Thm_GroundTheory_Global_ideleNorm_ideleEquiv
import Theorems.hex_7b.hex_b5.Thm_GroundTheory_Global_infiniteDecompositionMulEquiv_apply
import Theorems.hex_2b.hex_db.Thm_GroundTheory_Global_normHom_apply
import Theorems.hex_49.hex_7e.Thm_GroundTheory_Global_piRep_apply
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_43.hex_6f.Thm_GroundTheory_Global_smul_ideleClassMap
import Theorems.hex_f3.hex_0b.Thm_GroundTheory_Global_smul_mk
import Theorems.hex_fa.hex_dc.Thm_GroundTheory_GroupCoh_restrictEnd_apply
import Theorems.hex_83.hex_b3.Thm_GroundTheory_LocalField_StableFiltration_coe_smul_F
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_09.hex_a4.Thm_GroundTheory_LocalField_coe_smul_integerUnits
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_7f.hex_57.Thm_GroundTheory_ProfCoh_coe_galRootsOfUnityHom_apply
import Theorems.hex_a0.hex_65.Thm_GroundTheory_ProfCoh_galEquivDual_apply
import Theorems.hex_b9.hex_08.Thm_GroundTheory_ProfCoh_kummerCorrespondence_apply
import Theorems.hex_f7.hex_6c.Thm_GroundTheory_ProfCoh_kummerCorrespondence_symm_apply
import Theorems.hex_b0.hex_5a.Thm_GroundTheory_ProfCoh_kummerGroupEquivDual_apply
import Theorems.hex_a4.hex_aa.Thm_GroundTheory_ProfCoh_kummerPairingLeft_apply
import Theorems.hex_88.hex_fe.Thm_GroundTheory_ProfCoh_kummerPairingRight_apply
import Theorems.hex_37.hex_e8.Thm_P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_1a.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_ZeroOrHomog_add_3c6070472861
import Theorems.hex_bd.hex_79.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_ZeroOrHomog_mul_3fcb817ee60b
import Theorems.hex_71.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_IsRep_add_c719c188ed8b
import Theorems.hex_ca.hex_df.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_IsRep_mul_e9cf23a6149a
import Theorems.hex_16.hex_da.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_IsRep_one_8cdc6b0c1c43
import Theorems.hex_d6.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalAmple_IsRatio_add_865ac952e76e
import Theorems.hex_80.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalAmple_IsRatio_mul_92bf88d9b073
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_6b.hex_9e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_UpperNormalisation_charZero_of_isArithVar_9b85c159228d
import Theorems.hex_01.hex_ee.Thm_P2M_GroundTheory_Heights__Heights_IsDegZeroSmooth_mul_ac2f2d59f4e1
import Theorems.hex_90.hex_0b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_ChartInvertible_mul_6cd6215982f3
import Theorems.hex_09.hex_12.Thm_P2M_GroundTheory_Heights__Heights_PlaneSliceMass_line_ae198cc5be7f
import Theorems.hex_f9.hex_f8.Thm_P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
import Theorems.hex_93.hex_83.Thm_P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
import Theorems.hex_fb.hex_d7.Thm_P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
import Theorems.hex_e6.hex_45.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
import Theorems.hex_83.hex_bc.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
import Theorems.hex_43.hex_90.Thm_P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
import Theorems.hex_4a.hex_bf.Thm_P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21
import Theorems.hex_e8.hex_92.Thm_PositivityTheory_HtPt_Ci_Val_mul
import Theorems.hex_1a.hex_6c.Thm_PositivityTheory_HtPt_Ci_Val_one
import Theorems.hex_39.hex_a4.Thm_PositivityTheory_HtPt_Ci_Val_pow
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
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
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CompanionTheory.Ar.Small.GenFrame.rdHom_apply
attribute [local simp] GlobalTheory.CompanionTheory.Ar.Small.labelFin_val
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] GroundTheory.Automorphic.HermitianForm.equivOfIsometry_apply
attribute [local simp] GroundTheory.Automorphic.HermitianForm.restrict_apply
attribute [local simp] GroundTheory.Automorphic.conj_conj
attribute [local simp] GroundTheory.Automorphic.finiteAdeleUnitaryEquiv_apply
attribute [local simp] GroundTheory.Automorphic.matrixCoords_zero
attribute [local simp] GroundTheory.Automorphic.unitaryPiEquiv_apply
attribute [local simp] GroundTheory.FunctionField.Pic.deg_mk
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply
attribute [local simp] GroundTheory.Global.AdeleBaseChange.finiteAdeleMap_apply
attribute [local simp] GroundTheory.Global.AdeleBaseChange.finiteTensorHomeomorph_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_smul_sIdeles
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_standardOpenSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_snd
attribute [local simp] GroundTheory.Global.InfinitePlace.infiniteAdeleRingMap_apply
attribute [local simp] GroundTheory.Global.InfinitePlace.piPlacesOverEquiv_apply
attribute [local simp] GroundTheory.Global.InfinitePlace.tensorInfiniteAdeleRingHomeomorph_apply
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.SemiLocal.tensorHomeomorph_apply
attribute [local simp] GroundTheory.Global.coe_decomposition_smul_integerUnits
attribute [local simp] GroundTheory.Global.coe_decomposition_smul_integers
attribute [local simp] GroundTheory.Global.coe_decomposition_smul_units
attribute [local simp] GroundTheory.Global.coe_integerEquivAdicCompletionIntegers
attribute [local simp] GroundTheory.Global.coe_integerUnitsAddEquiv
attribute [local simp] GroundTheory.Global.coeff_permOfFun
attribute [local simp] GroundTheory.Global.cycSub_apply
attribute [local simp] GroundTheory.Global.decompositionMulEquiv_apply
attribute [local simp] GroundTheory.Global.ideleClassEquiv_ideleClassMap
attribute [local simp] GroundTheory.Global.ideleClassEquiv_mk
attribute [local simp] GroundTheory.Global.ideleClassEquiv_refl
attribute [local simp] GroundTheory.Global.ideleClassMap_mk
attribute [local simp] GroundTheory.Global.ideleClassNorm_ideleClassEquiv
attribute [local simp] GroundTheory.Global.ideleClassNorm_mk
attribute [local simp] GroundTheory.Global.ideleClassNorm_smul
attribute [local simp] GroundTheory.Global.ideleEquiv_ideleEmbedding
attribute [local simp] GroundTheory.Global.ideleNorm_ideleEquiv
attribute [local simp] GroundTheory.Global.infiniteDecompositionMulEquiv_apply
attribute [local simp] GroundTheory.Global.normHom_apply
attribute [local simp] GroundTheory.Global.piRep_apply
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] GroundTheory.Global.smul_ideleClassMap
attribute [local simp] GroundTheory.Global.smul_mk
attribute [local simp] GroundTheory.GroupCoh.restrictEnd_apply
attribute [local simp] GroundTheory.LocalField.StableFiltration.coe_smul_F
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.coe_smul_integerUnits
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] GroundTheory.ProfCoh.coe_galRootsOfUnityHom_apply
attribute [local simp] GroundTheory.ProfCoh.galEquivDual_apply
attribute [local simp] GroundTheory.ProfCoh.kummerCorrespondence_apply
attribute [local simp] GroundTheory.ProfCoh.kummerCorrespondence_symm_apply
attribute [local simp] GroundTheory.ProfCoh.kummerGroupEquivDual_apply
attribute [local simp] GroundTheory.ProfCoh.kummerPairingLeft_apply
attribute [local simp] GroundTheory.ProfCoh.kummerPairingRight_apply
attribute [local simp] P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
attribute [local simp] P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply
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
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Conj
open ModelNefness GlobalTheory.CompanionTheory.Ar.Top
namespace GlobalTheory.CompanionTheory.Ar.Conj
theorem _root_.solution : CurveSemiAbelianConjecture → RootLineDeRhamModel := by
  intro hC Ψ _ N M j p E _ _ _ H D hp hp2 hj hjN mu hdom hthr Wi hW
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨hprime, hPW, hchar, hdim⟩ := hW
  haveI : CharZero M.Ω := charZero_of_isArithVar M.arith
  obtain ⟨K, _, _, _, w, hwW, hbir, hwk⟩ := GlobalTheory.T.function_field_model_exists M.K M.ι Wi p hprime hchar hdim
  obtain ⟨C, hFF, hne, hv⟩ := GlobalTheory.T.function_field_curve_exists (ZMod p) K
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  obtain ⟨z, Y, h₀, h, hco, hfib⟩ := GlobalTheory.T.curve_through_coordinates D.X M.Ω D.ξ M.K M.ι M.y D.tie K C w
    (by rw [hwW]; exact hPW) hwk
  obtain ⟨hz, hi⟩ := hfib p (CharP.cast_eq_zero K p)
  have hg : IsCptGen D.ξ := D.tie.gen
  obtain ⟨φ, hφ, -⟩ := ValHom.exists_valAt_hom D.X M.Ω D.ξ K z h₀ hg
  let σ' : Ψ ⊕ Ψ → (𝓞 E →+* regAt D.ξ ⟨centre z, h₀⟩) := fun s => (D.σ s).codRestrict _ (D.reg _ hz s)
  have hσ' : Function.Injective σ' := fun s s' e => D.σ_inj (RingHom.ext fun a =>
    congrArg Subtype.val (RingHom.congr_fun e a))
  have hcard : Fintype.card (Ψ ⊕ Ψ) = Module.finrank ℚ E := by
    rw [Fintype.card_sum, ← D.card]; ring
  obtain ⟨χ, hχ, hχv⟩ := GlobalTheory.T.split_characters_unramified E (regAt D.ξ ⟨centre z, h₀⟩) K (Ψ ⊕ Ψ) p σ' φ hσ' hcard D.unram
  have hval : ∀ s a, ValAt D.ξ z (D.σ s a) (algebraMap (algebraicClosure (ZMod p) K) K (χ s a)) := fun s a =>
    (hφ _ _).2 ⟨D.reg _ hz s a, (hχv s a).symm⟩
  have hconj : ∀ τ a, χ (Sum.inr τ) a = χ (Sum.inl τ) (H.bar a) := fun τ a => Subtype.ext (by
    rw [hχv, hχv]
    exact congrArg φ (Subtype.ext (D.conj τ a)))
  have hconst : ∀ i (c : algebraicClosure (ZMod p) K), C.v i (algebraMap _ K c) ≤ 1 := fun i c =>
    hv i _ (mem_algebraicClosure_iff.1 c.2)
  obtain ⟨Vz, _, _, ⟨Mz⟩⟩ := lieModel_exists D.X D.t.G K z
  haveI : Smooth D.t.G.hom := D.t.semi.smooth
  haveI : FiniteDimensional K Vz := (GlobalTheory.T.lie_model_finite_projective D.X D.t.G K z Vz Mz).1
  obtain ⟨rz, hrz, -⟩ := lieModel_exists_unique_act D.X D.t.G K z Vz Mz (𝓞 E) D.t.act.act D.t.act.hom
    D.t.act.one D.t.act.mul D.t.act.add
  have hreg : ∀ q ∈ {q | InFibre D.ξ p q}, ∀ s a, D.σ s a ∈ regAt D.ξ q := fun q hq s a => D.reg q hq s a
  have hdisc : ∀ q ∈ {q | InFibre D.ξ p q}, unitAt D.ξ q ((NumberField.discr E : ℤ) : M.Ω) := fun q hq =>
    unitAt_int_of_fibre hp q hq D.unram
  choose Wf hW0 hWj hdegW using fun τ => flag_at E hg C z Y D.t.G D.t.semi.smooth D.t.act D.V D.L Vz Mz D.r rz
    D.act hrz (Ψ ⊕ Ψ) D.σ χ D.σ_inj hcard hχ h₀ h {q | InFibre D.ξ p q} hz hi hreg hdisc hval (Sum.inl τ)
    (D.b₁ τ) (D.ind₁ τ).1 (D.ind₁ τ).2 (D.flag₁ τ)
  choose Lf hL0 hLq hdegL using fun τ => flag_at E hg C z Y D.t.G D.t.semi.smooth D.t.act D.V D.L Vz Mz D.r rz
    D.act hrz (Ψ ⊕ Ψ) D.σ χ D.σ_inj hcard hχ h₀ h {q | InFibre D.ξ p q} hz hi hreg hdisc hval (Sum.inr τ)
    (D.b₂ τ) (D.ind₂ τ).1 (D.ind₂ τ).2 (D.flag₂ τ)
  have hxdeg : ∀ r, geoNum 1 Wi (fun _ => M.xdeg r) = coordDeg C w (M.xdeg r) := fun r => by
    rw [← hwW]
    exact GlobalTheory.T.function_field_degree_eq M.K M.ι p K C w (M.xdeg r) hFF hbir hwk
  let x : Ψ × Fin N → ℝ := fun r => (geoNum 1 Wi (fun _ => M.xdeg r) : ℝ)
  let wd : Ψ → ℕ → ℝ := fun τ i => (subDeg C (Y.lieLat Mz) (Wf τ i) : ℝ)
  let ld : Ψ → ℕ → ℝ := fun τ i => (subDeg C (Y.lieLat Mz) (Lf τ i) : ℝ)
  have hx1 : ∀ τ (i : Fin N), (i : ℕ) < j → x (τ, i) = wd τ (i + 1) - wd τ i := by
    intro τ i hij
    obtain ⟨e₀, hdo⟩ := D.deg₁ τ i hij
    have h1 := GlobalTheory.T.curve_lattice_degree_formula D.X M.Ω D.ξ K C z Y M.K M.ι M.y w _ {q | InFibre D.ξ p q} _ e₀ h₀ h D.tie hco hz hi hdo
    have h2 := GlobalTheory.T.curve_degree_unique D.X M.Ω D.ξ K C z Y _ _ _ hg h1 (hdegW τ ⟨i, hij⟩)
    simp only [x, wd, hxdeg, h2]
    push_cast
    rfl
  have hx2 : ∀ τ (i : Fin N), j ≤ (i : ℕ) → x (τ, i) = -(ld τ (N - 1 - i + 1) - ld τ (N - 1 - i)) := by
    intro τ i hij
    have hlt : N - 1 - (i : ℕ) < N - j := by have := i.2; omega
    obtain ⟨e₀, hdo⟩ := D.deg₂ τ i hlt hij
    have h1 := GlobalTheory.T.curve_lattice_degree_formula D.X M.Ω D.ξ K C z Y M.K M.ι M.y w _ {q | InFibre D.ξ p q} _ e₀ h₀ h D.tie hco hz hi hdo
    have h2 := GlobalTheory.T.curve_degree_unique D.X M.Ω D.ξ K C z Y _ _ _ hg h1 (hdegL τ ⟨N - 1 - i, hlt⟩)
    have h3 : coordDeg C w (-M.xdeg (τ, i)) = -coordDeg C w (M.xdeg (τ, i)) := by
      simp [coordDeg]
    rw [h3] at h2
    have h4 : coordDeg C w (M.xdeg (τ, i)) = -(subDeg C (Y.lieLat Mz) (Lf τ (N - 1 - i + 1)) -
        subDeg C (Y.lieLat Mz) (Lf τ (N - 1 - i))) := by
      rw [← neg_eq_iff_eq_neg]; exact h2
    simp only [x, ld, hxdeg, h4]
    push_cast
    rfl
  obtain ⟨hgap, heq⟩ := GlobalTheory.T.nef_threshold_gap_condition Ψ N j p mu x wd ld hp2 hj hjN hdom hthr hx1 hx2
  have hfin := hC E H D.X D.t D.pow (algebraicClosure (ZMod p) K) K p hp2 C z Y hne hconst
    (fun i => D.fib ⟨_, h i⟩ (hi i)) Vz Mz rz hrz Ψ χ hχ hconj j (N - j) _ Wf Lf hj (by omega) hW0 hL0 hWj hLq hgap
  have hfin' : 0 ≤ ∑ r : Ψ × Fin N, -mu r.1 r.2 * x r := heq ▸ hfin
  have hcd : M.curveDeg mu 0 Wi = ∑ r : Ψ × Fin N, -mu r.1 r.2 * x r := by
    unfold RootModel.curveDeg
    rw [Fintype.sum_option]
    simp only [RootModel.coef, RootModel.line, M.x_deg, zero_div, zero_mul, zero_add, x]
  rw [hcd]
  exact hfin'
end GlobalTheory.CompanionTheory.Ar.Conj
