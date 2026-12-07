-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HalfInt.half_integral_eisenstein_continuation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:21:35.057035+00:00
-- url     : https://prove2.me/submissions/40481d5f-2df9-4191-bb6c-25403a4df798

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_38.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HalfIntegralEisensteinContinuation
import Theorems.hex_da.hex_36.Thm_GlobalTheory_CompanionTheory_HalfInt_norm_ee_mul
import Theorems.hex_44.hex_f5.Thm_GlobalTheory_CompanionTheory_HalfInt_rpow_le_add
import Theorems.hex_e2.hex_11.Thm_GlobalTheory_CompanionTheory_HalfInt_poly_le_exp
import Theorems.hex_3e.hex_94.Thm_GlobalTheory_CompanionTheory_HalfInt_assemble
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_1e.Thm_GroundTheory_Automorphic_FourierWhittaker_coe_blockGL
import Theorems.hex_aa.hex_be.Thm_GroundTheory_Automorphic_FourierWhittaker_matEquiv_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_a5.hex_7c.Thm_GroundTheory_Automorphic_GodementSection_coe_localChar
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_52.hex_ca.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightTranslateEnd
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_3c.hex_59.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_castSucc
import Theorems.hex_04.hex_0b.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_last
import Theorems.hex_14.hex_cc.Thm_GroundTheory_Automorphic_Reduction_coe_blockOneHom
import Theorems.hex_2d.hex_d9.Thm_GroundTheory_Automorphic_Reduction_coe_diagUnits
import Theorems.hex_74.hex_aa.Thm_GroundTheory_Automorphic_Reduction_finAt_apply
import Theorems.hex_a0.hex_32.Thm_GroundTheory_Automorphic_Reduction_finEval_apply
import Theorems.hex_47.hex_cb.Thm_GroundTheory_Automorphic_Reduction_glNormOneSplitting_symm_apply
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
import Theorems.hex_d1.hex_45.Thm_GroundTheory_Automorphic_Reduction_infEval_apply
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_96.hex_0f.Thm_GroundTheory_Automorphic_Spherical_Bdd_add
import Theorems.hex_b2.hex_6e.Thm_GroundTheory_Automorphic_Spherical_Bdd_mono
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_ad.hex_41.Thm_GroundTheory_Automorphic_coe_diagConj
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_e5.hex_41.Thm_GroundTheory_Automorphic_diagUnipotentHomeomorph_apply
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_a4.hex_54.Thm_GroundTheory_Automorphic_iwasawaDelta_one
import Theorems.hex_f0.hex_d0.Thm_GroundTheory_Global_AdeleBaseChange_finiteAdeleMap_apply
import Theorems.hex_0e.hex_83.Thm_GroundTheory_Global_AdeleBaseChange_finiteTensorHomeomorph_apply
import Theorems.hex_32.hex_b8.Thm_GroundTheory_Global_CyclotomicSymbol_ideleClassSymbol_mk
import Theorems.hex_5c.hex_b1.Thm_GroundTheory_Global_Cyclotomic_padicEquiv_apply
import Theorems.hex_02.hex_39.Thm_GroundTheory_Global_Cyclotomic_padicEquiv_symm_apply
import Theorems.hex_95.hex_a8.Thm_GroundTheory_Global_Cyclotomic_val_unitsPadicEquiv_apply
import Theorems.hex_62.hex_f0.Thm_GroundTheory_Global_FiniteSubfield_coe_openSubgroup
import Theorems.hex_b1.hex_34.Thm_GroundTheory_Global_FiniteSubfield_quotientGaloisEquiv_mk
import Theorems.hex_44.hex_26.Thm_GroundTheory_Global_HeckeCharacter_coeffTerm_bot
import Theorems.hex_c5.hex_f3.Thm_GroundTheory_Global_HeckeCharacter_toIdele_diagonal
import Theorems.hex_b7.hex_a6.Thm_GroundTheory_Global_IdeleClassGroup_ideleModule_mk
import Theorems.hex_19.hex_3c.Thm_GroundTheory_Global_IdeleClassLimit_classFieldTheory_deg
import Theorems.hex_e4.hex_07.Thm_GroundTheory_Global_IdeleClassLimit_coe_coe_kerEquiv
import Theorems.hex_0a.hex_75.Thm_GroundTheory_Global_IdeleClassLimit_lift_of
import Theorems.hex_13.hex_e3.Thm_GroundTheory_Global_IdeleClassLimit_of_ideleClassMap
import Theorems.hex_4c.hex_17.Thm_GroundTheory_Global_IdeleGroup_coe_finiteComponent
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_7b.hex_4e.Thm_GroundTheory_Global_IdeleGroup_coe_smul_sIdeles
import Theorems.hex_c7.hex_30.Thm_GroundTheory_Global_IdeleGroup_coe_standardOpenSubgroupEquiv_symm_apply
import Theorems.hex_f7.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_unitsToUnits
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_68.hex_95.Thm_GroundTheory_Global_IdeleGroup_finiteComponent_finiteUnitsSingle
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_32.hex_dd.Thm_GroundTheory_Global_IdeleGroup_finiteProj_infiniteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_7d.hex_23.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_finiteEmbedding
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_f4.hex_50.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_fst
import Theorems.hex_00.hex_61.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_snd
import Theorems.hex_2c.hex_27.Thm_GroundTheory_Global_IdeleGroup_toFinite_ofFinite
import Theorems.hex_be.hex_54.Thm_GroundTheory_Global_IdeleGroup_toInfinite_ofFinite
import Theorems.hex_53.hex_31.Thm_GroundTheory_Global_IdeleMap_continuousIdeleMap_apply
import Theorems.hex_cb.hex_5c.Thm_GroundTheory_Global_InfinitePlace_infiniteAdeleRingMap_apply
import Theorems.hex_de.hex_95.Thm_GroundTheory_Global_InfinitePlace_piPlacesOverEquiv_apply
import Theorems.hex_3f.hex_a2.Thm_GroundTheory_Global_InfinitePlace_tensorInfiniteAdeleRingHomeomorph_apply
import Theorems.hex_d1.hex_8e.Thm_GroundTheory_Global_Modulus_quotientMapCongruenceEquiv_mk
import Theorems.hex_9b.hex_99.Thm_GroundTheory_Global_Modulus_rayClassGroupEquiv_of_real_eq_univ_mk
import Theorems.hex_07.hex_3a.Thm_GroundTheory_Global_RationalSymbol_coe_primeRat
import Theorems.hex_eb.hex_4b.Thm_GroundTheory_Global_RationalSymbol_quotientPositiveRealFactorEquiv_mk
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_c6.hex_ff.Thm_GroundTheory_Global_SemiLocal_tensorHomeomorph_apply
import Theorems.hex_f8.hex_84.Thm_GroundTheory_Global_adeleRing_mul_fst
import Theorems.hex_18.hex_00.Thm_GroundTheory_Global_adeleRing_mul_snd
import Theorems.hex_5d.hex_d8.Thm_GroundTheory_Global_charBar_restrictNormalHom
import Theorems.hex_91.hex_74.Thm_GroundTheory_Global_coe_circleToUnits
import Theorems.hex_18.hex_8f.Thm_GroundTheory_Global_coe_decomposition_smul_integerUnits
import Theorems.hex_f5.hex_64.Thm_GroundTheory_Global_coe_decomposition_smul_integers
import Theorems.hex_28.hex_70.Thm_GroundTheory_Global_coe_decomposition_smul_units
import Theorems.hex_0c.hex_34.Thm_GroundTheory_Global_coe_finiteSingleUnits
import Theorems.hex_17.hex_07.Thm_GroundTheory_Global_coe_integerEquivAdicCompletionIntegers
import Theorems.hex_36.hex_50.Thm_GroundTheory_Global_coe_integerUnitsAddEquiv
import Theorems.hex_8a.hex_a7.Thm_GroundTheory_Global_coe_toCircleHom
import Theorems.hex_bc.hex_8f.Thm_GroundTheory_Global_coeff_permOfFun
import Theorems.hex_10.hex_a7.Thm_GroundTheory_Global_cycSub_apply
import Theorems.hex_b1.hex_46.Thm_GroundTheory_Global_decompositionMulEquiv_apply
import Theorems.hex_85.hex_b5.Thm_GroundTheory_Global_divisorSum_bot
import Theorems.hex_0d.hex_5b.Thm_GroundTheory_Global_finiteAdeleEval_apply
import Theorems.hex_e2.hex_48.Thm_GroundTheory_Global_finiteAdeleInr_fst
import Theorems.hex_ad.hex_96.Thm_GroundTheory_Global_finiteAdeleInr_snd
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
import Theorems.hex_4e.hex_66.Thm_GroundTheory_Global_gaussianSchwartz_apply
import Theorems.hex_13.hex_f0.Thm_GroundTheory_Global_idealDivisors_bot
import Theorems.hex_d9.hex_97.Thm_GroundTheory_Global_ideleClassEquiv_ideleClassMap
import Theorems.hex_91.hex_d9.Thm_GroundTheory_Global_ideleClassEquiv_mk
import Theorems.hex_f8.hex_99.Thm_GroundTheory_Global_ideleClassEquiv_refl
import Theorems.hex_22.hex_ce.Thm_GroundTheory_Global_ideleClassMap_mk
import Theorems.hex_2c.hex_7d.Thm_GroundTheory_Global_ideleClassNorm_ideleClassEquiv
import Theorems.hex_35.hex_84.Thm_GroundTheory_Global_ideleClassNorm_mk
import Theorems.hex_8b.hex_8c.Thm_GroundTheory_Global_ideleClassNorm_smul
import Theorems.hex_5b.hex_a7.Thm_GroundTheory_Global_ideleEquiv_ideleEmbedding
import Theorems.hex_50.hex_db.Thm_GroundTheory_Global_ideleNorm_ideleEquiv
import Theorems.hex_5c.hex_1d.Thm_GroundTheory_Global_ideleSymbol_finiteEmbedding
import Theorems.hex_1d.hex_a8.Thm_GroundTheory_Global_ideleSymbol_ideleNorm
import Theorems.hex_b5.hex_eb.Thm_GroundTheory_Global_ideleSymbol_infiniteEmbedding
import Theorems.hex_f4.hex_5f.Thm_GroundTheory_Global_infiniteAdeleInl_fst
import Theorems.hex_d3.hex_d5.Thm_GroundTheory_Global_infiniteAdeleInl_snd
import Theorems.hex_7b.hex_b5.Thm_GroundTheory_Global_infiniteDecompositionMulEquiv_apply
import Theorems.hex_73.hex_db.Thm_GroundTheory_Global_infinitePlaceIncl_snd
import Theorems.hex_2b.hex_db.Thm_GroundTheory_Global_normHom_apply
import Theorems.hex_49.hex_7e.Thm_GroundTheory_Global_piRep_apply
import Theorems.hex_ff.hex_84.Thm_GroundTheory_Global_reciprocityMapEquiv_mk
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_f6.hex_f3.Thm_GroundTheory_Global_restrictAb_artinMap
import Theorems.hex_59.hex_10.Thm_GroundTheory_Global_restrictScalarsHom_apply
import Theorems.hex_43.hex_6f.Thm_GroundTheory_Global_smul_ideleClassMap
import Theorems.hex_f3.hex_0b.Thm_GroundTheory_Global_smul_mk
import Theorems.hex_fa.hex_dc.Thm_GroundTheory_GroupCoh_restrictEnd_apply
import Theorems.hex_08.hex_c3.Thm_GroundTheory_LocalField_Abstract_IsAbelianExtension_mono
import Theorems.hex_8c.hex_8a.Thm_GroundTheory_LocalField_Abstract_coe_conjHom
import Theorems.hex_e1.hex_3d.Thm_GroundTheory_LocalField_Abstract_cosetConj_mk
import Theorems.hex_52.hex_33.Thm_GroundTheory_LocalField_Abstract_limitConj_mk
import Theorems.hex_98.hex_11.Thm_GroundTheory_LocalField_CongrData_add
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_3d.hex_56.Thm_GroundTheory_LocalField_IsCharacter_add
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul
import Theorems.hex_32.hex_4a.Thm_GroundTheory_LocalField_IsElementaryAt_mono
import Theorems.hex_a5.hex_1d.Thm_GroundTheory_LocalField_IsElementary_mono
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_83.hex_b3.Thm_GroundTheory_LocalField_StableFiltration_coe_smul_F
import Theorems.hex_25.hex_45.Thm_GroundTheory_LocalField_abelianRestrict_mk
import Theorems.hex_82.hex_17.Thm_GroundTheory_LocalField_charRep_apply
import Theorems.hex_b2.hex_95.Thm_GroundTheory_LocalField_coe_conjUnits
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_54.hex_36.Thm_GroundTheory_LocalField_coe_integerAlgEquivOfAlgEquiv_apply
import Theorems.hex_5d.hex_15.Thm_GroundTheory_LocalField_coe_integerEquivOfVle
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_09.hex_a4.Thm_GroundTheory_LocalField_coe_smul_integerUnits
import Theorems.hex_20.hex_2a.Thm_GroundTheory_LocalField_fixingSubgroupHomeomorph_apply
import Theorems.hex_21.hex_09.Thm_GroundTheory_LocalField_galoisEquivResidue_apply
import Theorems.hex_6e.hex_c4.Thm_GroundTheory_LocalField_herbrandPhiOrderIso_apply
import Theorems.hex_d7.hex_10.Thm_GroundTheory_LocalField_herbrandPhi_herbrandPsi
import Theorems.hex_a8.hex_04.Thm_GroundTheory_LocalField_herbrandPsi_herbrandPhi
import Theorems.hex_9c.hex_68.Thm_GroundTheory_LocalField_herbrandPsi_zero
import Theorems.hex_d9.hex_5d.Thm_GroundTheory_LocalField_integerToCompleted_apply
import Theorems.hex_2f.hex_0e.Thm_GroundTheory_LocalField_localClassFieldData_deg
import Theorems.hex_45.hex_73.Thm_GroundTheory_LocalField_localClassFieldData_val
import Theorems.hex_04.hex_b8.Thm_GroundTheory_LocalField_localClassFieldTheory_deg
import Theorems.hex_83.hex_4a.Thm_GroundTheory_LocalField_localClassFieldTheory_val
import Theorems.hex_41.hex_1c.Thm_GroundTheory_LocalField_lowerIndex_inv
import Theorems.hex_fe.hex_dd.Thm_GroundTheory_LocalField_lowerIndex_one
import Theorems.hex_cf.hex_63.Thm_GroundTheory_LocalField_lowerIndex_restrictScalars
import Theorems.hex_fe.hex_f8.Thm_GroundTheory_LocalField_maximalUnramifiedExtensionGaloisEquiv_apply
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_40.hex_4f.Thm_GroundTheory_LocalField_ramificationQuotientToUnits_mk
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_6b.hex_d3.Thm_GroundTheory_LocalField_restrictScalarsHom_apply
import Theorems.hex_86.hex_6a.Thm_GroundTheory_LocalField_rootEval_C
import Theorems.hex_82.hex_ae.Thm_GroundTheory_LocalField_rootEval_X
import Theorems.hex_59.hex_4d.Thm_GroundTheory_LocalField_selfDual_apply
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_54.hex_03.Thm_GroundTheory_LocalField_upperRamificationGroup_herbrandPhi
import Theorems.hex_d8.hex_72.Thm_GroundTheory_LocalField_upperRamificationGroup_zero
import Theorems.hex_7f.hex_57.Thm_GroundTheory_ProfCoh_coe_galRootsOfUnityHom_apply
import Theorems.hex_a0.hex_65.Thm_GroundTheory_ProfCoh_galEquivDual_apply
import Theorems.hex_b9.hex_08.Thm_GroundTheory_ProfCoh_kummerCorrespondence_apply
import Theorems.hex_f7.hex_6c.Thm_GroundTheory_ProfCoh_kummerCorrespondence_symm_apply
import Theorems.hex_b0.hex_5a.Thm_GroundTheory_ProfCoh_kummerGroupEquivDual_apply
import Theorems.hex_a4.hex_aa.Thm_GroundTheory_ProfCoh_kummerPairingLeft_apply
import Theorems.hex_88.hex_fe.Thm_GroundTheory_ProfCoh_kummerPairingRight_apply
import Theorems.hex_10.hex_f2.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_07c502f74a67
import Theorems.hex_2f.hex_f6.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_8b9feb6314fb
import Theorems.hex_22.hex_07.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
import Theorems.hex_44.hex_1d.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
import Theorems.hex_4f.hex_fd.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
import Theorems.hex_59.hex_ff.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a
import Theorems.hex_37.hex_e8.Thm_P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7
import Theorems.hex_26.hex_97.Thm_P2M_GroundTheory_Global_traceForm__apply_f7b017a4f6bf
import Theorems.hex_f9.hex_f8.Thm_P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
import Theorems.hex_93.hex_83.Thm_P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
import Theorems.hex_fb.hex_d7.Thm_P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
import Theorems.hex_e6.hex_45.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
import Theorems.hex_83.hex_bc.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
import Theorems.hex_43.hex_90.Thm_P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
import Theorems.hex_4a.hex_bf.Thm_P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.FourierWhittaker.coe_blockGL
attribute [local simp] GroundTheory.Automorphic.FourierWhittaker.matEquiv_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.GodementSection.coe_localChar
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.AdL_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.Ad_one
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_Ad
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_bracket
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightDerivEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightTranslateEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.derivLie_apply
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.chamberCoords_castSucc
attribute [local simp] GroundTheory.Automorphic.Reduction.chamberCoords_last
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_blockOneHom
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_diagUnits
attribute [local simp] GroundTheory.Automorphic.Reduction.finAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.finEval_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.glNormOneSplitting_symm_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infEval_apply
attribute [local simp] GroundTheory.Automorphic.RestrictedProduct.matrixUnitsEquiv_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.coe_restrict_apply
attribute [local simp] GroundTheory.Automorphic.coe_diagConj
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.diagUnipotentHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
attribute [local simp] GroundTheory.Automorphic.iwasawaDelta_one
attribute [local simp] GroundTheory.Global.AdeleBaseChange.finiteAdeleMap_apply
attribute [local simp] GroundTheory.Global.AdeleBaseChange.finiteTensorHomeomorph_apply
attribute [local simp] GroundTheory.Global.Cyclotomic.padicEquiv_apply
attribute [local simp] GroundTheory.Global.Cyclotomic.padicEquiv_symm_apply
attribute [local simp] GroundTheory.Global.Cyclotomic.val_unitsPadicEquiv_apply
attribute [local simp] GroundTheory.Global.CyclotomicSymbol.ideleClassSymbol_mk
attribute [local simp] GroundTheory.Global.FiniteSubfield.coe_openSubgroup
attribute [local simp] GroundTheory.Global.FiniteSubfield.quotientGaloisEquiv_mk
attribute [local simp] GroundTheory.Global.HeckeCharacter.coeffTerm_bot
attribute [local simp] GroundTheory.Global.HeckeCharacter.toIdele_diagonal
attribute [local simp] GroundTheory.Global.IdeleClassGroup.ideleModule_mk
attribute [local simp] GroundTheory.Global.IdeleClassLimit.classFieldTheory_deg
attribute [local simp] GroundTheory.Global.IdeleClassLimit.coe_coe_kerEquiv
attribute [local simp] GroundTheory.Global.IdeleClassLimit.lift_of
attribute [local simp] GroundTheory.Global.IdeleClassLimit.of_ideleClassMap
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteComponent
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_smul_sIdeles
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_standardOpenSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_unitsToUnits
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteComponent_finiteUnitsSingle
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.toFinite_ofFinite
attribute [local simp] GroundTheory.Global.IdeleGroup.toInfinite_ofFinite
attribute [local simp] GroundTheory.Global.IdeleMap.continuousIdeleMap_apply
attribute [local simp] GroundTheory.Global.InfinitePlace.infiniteAdeleRingMap_apply
attribute [local simp] GroundTheory.Global.InfinitePlace.piPlacesOverEquiv_apply
attribute [local simp] GroundTheory.Global.InfinitePlace.tensorInfiniteAdeleRingHomeomorph_apply
attribute [local simp] GroundTheory.Global.Modulus.quotientMapCongruenceEquiv_mk
attribute [local simp] GroundTheory.Global.Modulus.rayClassGroupEquiv_of_real_eq_univ_mk
attribute [local simp] GroundTheory.Global.RationalSymbol.coe_primeRat
attribute [local simp] GroundTheory.Global.RationalSymbol.quotientPositiveRealFactorEquiv_mk
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.SemiLocal.tensorHomeomorph_apply
attribute [local simp] GroundTheory.Global.adeleRing_mul_fst
attribute [local simp] GroundTheory.Global.adeleRing_mul_snd
attribute [local simp] GroundTheory.Global.charBar_restrictNormalHom
attribute [local simp] GroundTheory.Global.coe_circleToUnits
attribute [local simp] GroundTheory.Global.coe_decomposition_smul_integerUnits
attribute [local simp] GroundTheory.Global.coe_decomposition_smul_integers
attribute [local simp] GroundTheory.Global.coe_decomposition_smul_units
attribute [local simp] GroundTheory.Global.coe_finiteSingleUnits
attribute [local simp] GroundTheory.Global.coe_integerEquivAdicCompletionIntegers
attribute [local simp] GroundTheory.Global.coe_integerUnitsAddEquiv
attribute [local simp] GroundTheory.Global.coe_toCircleHom
attribute [local simp] GroundTheory.Global.coeff_permOfFun
attribute [local simp] GroundTheory.Global.cycSub_apply
attribute [local simp] GroundTheory.Global.decompositionMulEquiv_apply
attribute [local simp] GroundTheory.Global.divisorSum_bot
attribute [local simp] GroundTheory.Global.finiteAdeleEval_apply
attribute [local simp] GroundTheory.Global.finiteAdeleInr_fst
attribute [local simp] GroundTheory.Global.finiteAdeleInr_snd
attribute [local simp] GroundTheory.Global.finiteAdeleSingleAdd_apply_self
attribute [local simp] GroundTheory.Global.gaussianSchwartz_apply
attribute [local simp] GroundTheory.Global.idealDivisors_bot
attribute [local simp] GroundTheory.Global.ideleClassEquiv_ideleClassMap
attribute [local simp] GroundTheory.Global.ideleClassEquiv_mk
attribute [local simp] GroundTheory.Global.ideleClassEquiv_refl
attribute [local simp] GroundTheory.Global.ideleClassMap_mk
attribute [local simp] GroundTheory.Global.ideleClassNorm_ideleClassEquiv
attribute [local simp] GroundTheory.Global.ideleClassNorm_mk
attribute [local simp] GroundTheory.Global.ideleClassNorm_smul
attribute [local simp] GroundTheory.Global.ideleEquiv_ideleEmbedding
attribute [local simp] GroundTheory.Global.ideleNorm_ideleEquiv
attribute [local simp] GroundTheory.Global.ideleSymbol_finiteEmbedding
attribute [local simp] GroundTheory.Global.ideleSymbol_ideleNorm
attribute [local simp] GroundTheory.Global.ideleSymbol_infiniteEmbedding
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_fst
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_snd
attribute [local simp] GroundTheory.Global.infiniteDecompositionMulEquiv_apply
attribute [local simp] GroundTheory.Global.infinitePlaceIncl_snd
attribute [local simp] GroundTheory.Global.normHom_apply
attribute [local simp] GroundTheory.Global.piRep_apply
attribute [local simp] GroundTheory.Global.reciprocityMapEquiv_mk
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] GroundTheory.Global.restrictAb_artinMap
attribute [local simp] GroundTheory.Global.restrictScalarsHom_apply
attribute [local simp] GroundTheory.Global.smul_ideleClassMap
attribute [local simp] GroundTheory.Global.smul_mk
attribute [local simp] GroundTheory.GroupCoh.restrictEnd_apply
attribute [local simp] GroundTheory.LocalField.Abstract.coe_conjHom
attribute [local simp] GroundTheory.LocalField.Abstract.cosetConj_mk
attribute [local simp] GroundTheory.LocalField.Abstract.limitConj_mk
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom
attribute [local simp] GroundTheory.LocalField.StableFiltration.coe_smul_F
attribute [local simp] GroundTheory.LocalField.abelianRestrict_mk
attribute [local simp] GroundTheory.LocalField.charRep_apply
attribute [local simp] GroundTheory.LocalField.coe_conjUnits
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.coe_integerAlgEquivOfAlgEquiv_apply
attribute [local simp] GroundTheory.LocalField.coe_integerEquivOfVle
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.coe_smul_integerUnits
attribute [local simp] GroundTheory.LocalField.fixingSubgroupHomeomorph_apply
attribute [local simp] GroundTheory.LocalField.galoisEquivResidue_apply
attribute [local simp] GroundTheory.LocalField.herbrandPhiOrderIso_apply
attribute [local simp] GroundTheory.LocalField.herbrandPhi_herbrandPsi
attribute [local simp] GroundTheory.LocalField.herbrandPsi_herbrandPhi
attribute [local simp] GroundTheory.LocalField.herbrandPsi_zero
attribute [local simp] GroundTheory.LocalField.integerToCompleted_apply
attribute [local simp] GroundTheory.LocalField.localClassFieldData_deg
attribute [local simp] GroundTheory.LocalField.localClassFieldData_val
attribute [local simp] GroundTheory.LocalField.localClassFieldTheory_deg
attribute [local simp] GroundTheory.LocalField.localClassFieldTheory_val
attribute [local simp] GroundTheory.LocalField.lowerIndex_inv
attribute [local simp] GroundTheory.LocalField.lowerIndex_one
attribute [local simp] GroundTheory.LocalField.lowerIndex_restrictScalars
attribute [local simp] GroundTheory.LocalField.maximalUnramifiedExtensionGaloisEquiv_apply
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.ramificationQuotientToUnits_mk
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.restrictScalarsHom_apply
attribute [local simp] GroundTheory.LocalField.rootEval_C
attribute [local simp] GroundTheory.LocalField.rootEval_X
attribute [local simp] GroundTheory.LocalField.selfDual_apply
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] GroundTheory.LocalField.upperRamificationGroup_herbrandPhi
attribute [local simp] GroundTheory.LocalField.upperRamificationGroup_zero
attribute [local simp] GroundTheory.ProfCoh.coe_galRootsOfUnityHom_apply
attribute [local simp] GroundTheory.ProfCoh.galEquivDual_apply
attribute [local simp] GroundTheory.ProfCoh.kummerCorrespondence_apply
attribute [local simp] GroundTheory.ProfCoh.kummerCorrespondence_symm_apply
attribute [local simp] GroundTheory.ProfCoh.kummerGroupEquivDual_apply
attribute [local simp] GroundTheory.ProfCoh.kummerPairingLeft_apply
attribute [local simp] GroundTheory.ProfCoh.kummerPairingRight_apply
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_07c502f74a67
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_8b9feb6314fb
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a
attribute [local simp] P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7
attribute [local simp] P2M_GroundTheory_Global_traceForm__apply_f7b017a4f6bf
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
attribute [local simp] P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21



set_option autoImplicit false
noncomputable section
open Ad3 Ad3.S Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfInt
namespace GlobalTheory.CompanionTheory.HalfInt
theorem _root_.solution : A0 → A1 → W0 → W1 → W2 → P2 → E0 := by
  intro hA0 hA1 hW0 hW1 hW2 hP2 M k ν _ h2 c
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ((ν : ℝ) + 1 - k) / 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = ((k : ℝ) - ν) / 2 := ⟨_, rfl⟩
  have hab : a + b = 1 / 2 := by rw [ha, hb]; ring
  have hal : ∀ s : ℂ, al k ν s = s / 2 + (a : ℂ) := fun s => by
    unfold al; rw [ha]; push_cast; ring
  have hbe : ∀ s : ℂ, be k ν s = s / 2 + (b : ℂ) := fun s => by
    unfold be; rw [hb]; push_cast; ring
  have hal1 : ∀ s : ℂ, al k ν s + 1 = s / 2 + ((a + 1 : ℝ) : ℂ) := fun s => by
    rw [hal]; push_cast; ring
  obtain ⟨C0, A0f, hA0d, hA0id, hA0b⟩ := hA0 M h2 c
  obtain ⟨C1, B, h1⟩ := hA1 M h2 c
  choose! An hAd hAid hAb using h1
  obtain ⟨Ψ, hΨd, hΨm, hΨid, hΨb⟩ := hW2 (B + 2) a b
  obtain ⟨hΦd, -, hΦb⟩ := hW0 (a + 1) b
  have hBc : (((B + 2 : ℕ)) : ℝ) = (B : ℝ) + 2 := by push_cast; ring
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hsubΨ : HP (1 / 4) ⊆ HP (1 - a - b - ((B + 2 : ℕ) : ℝ)) := by
    intro s hs
    have hs' : 1 / 4 < s.re := hs
    show 1 - a - b - ((B + 2 : ℕ) : ℝ) < s.re
    rw [hBc]; linarith
  have hsubΦ : HP (1 / 4) ⊆ HP (1 - (a + 1) - b) := by
    intro s hs
    have hs' : 1 / 4 < s.re := hs
    show 1 - (a + 1) - b < s.re
    linarith

  obtain ⟨Q, hQ⟩ : ∃ Q : ℂ → ℂ, ∀ s, Q s = A0f s * (2 * al k ν s * Phi (al k ν s + 1) (be k ν s) 0) :=
    ⟨_, fun _ => rfl⟩
  have hQd : DifferentiableOn ℂ Q (HP (1 / 4)) := by
    have e : Q = fun s => A0f s * (2 * (s / 2 + (a : ℂ)) *
        Phi (s / 2 + ((a + 1 : ℝ) : ℂ)) (s / 2 + (b : ℂ)) 0) :=
      funext fun s => by rw [hQ, hal1, hal, hbe]
    rw [e]
    refine hA0d.mul (DifferentiableOn.mul ?_ ((hΦd 0).mono hsubΦ))
    fun_prop
  have hQb : ∀ b' : ℝ, ∃ C : ℝ, ∀ s : ℂ, 1 / 4 < s.re → s.re ≤ b' →
      ‖Q s‖ ≤ C * Real.exp (C * s.im ^ 2) := by
    intro b'
    obtain ⟨C3, hC3⟩ := hΦb (1 / 2) b' (by norm_num)
    obtain ⟨D, hD0, hD⟩ := poly_le_exp 5 (|b'| + 1)
    refine ⟨|C0| * (1 + 2 * |a|) * |C3| * D + |C3| + 5, fun s hs hsb => ?_⟩
    have hsq := sq_nonneg s.im
    have hsabs : |s.re| ≤ |b'| + 1 := by
      rw [abs_of_pos (by linarith)]
      have := le_abs_self b'
      linarith
    have hP : (1 + ‖s‖) ^ 5 ≤ D * Real.exp (5 * s.im ^ 2) := by
      have := hD s hsabs
      push_cast at this
      exact this
    have n1 : ‖A0f s‖ ≤ |C0| * (1 + ‖s‖) ^ 4 := by
      refine (hA0b s hs).trans ?_
      have := le_abs_self C0
      gcongr
    have n2 : ‖2 * al k ν s‖ ≤ (1 + 2 * |a|) * (1 + ‖s‖) := by
      have e : 2 * al k ν s = s + 2 * (a : ℂ) := by rw [hal]; ring
      rw [e]
      have h3 : ‖2 * (a : ℂ)‖ = 2 * |a| := by simp
      have h4 := norm_add_le s (2 * (a : ℂ))
      rw [h3] at h4
      nlinarith [abs_nonneg a, norm_nonneg s]
    have n3 : ‖Phi (al k ν s + 1) (be k ν s) 0‖ ≤ |C3| * Real.exp (|C3| * s.im ^ 2) := by
      rw [hal1, hbe]
      refine (hC3 s 0 (by linarith) hsb).trans ?_
      have := le_abs_self C3
      gcongr
    rw [hQ]
    calc ‖A0f s * (2 * al k ν s * Phi (al k ν s + 1) (be k ν s) 0)‖
        = ‖A0f s‖ * (‖2 * al k ν s‖ * ‖Phi (al k ν s + 1) (be k ν s) 0‖) := by
          rw [norm_mul, norm_mul]
      _ ≤ (|C0| * (1 + ‖s‖) ^ 4) * (((1 + 2 * |a|) * (1 + ‖s‖)) *
          (|C3| * Real.exp (|C3| * s.im ^ 2))) := by gcongr
      _ = (|C0| * (1 + 2 * |a|) * |C3|) * (1 + ‖s‖) ^ 5 * Real.exp (|C3| * s.im ^ 2) := by ring
      _ ≤ (|C0| * (1 + 2 * |a|) * |C3|) * (D * Real.exp (5 * s.im ^ 2)) *
          Real.exp (|C3| * s.im ^ 2) := by gcongr
      _ = (|C0| * (1 + 2 * |a|) * |C3| * D) * Real.exp ((5 + |C3|) * s.im ^ 2) := by
          rw [add_mul, Real.exp_add]; ring
      _ ≤ _ := by
          have h5 : |C0| * (1 + 2 * |a|) * |C3| * D ≤ |C0| * (1 + 2 * |a|) * |C3| * D + |C3| + 5 := by
            have := abs_nonneg C3
            linarith
          have h6 : 5 + |C3| ≤ |C0| * (1 + 2 * |a|) * |C3| * D + |C3| + 5 := by
            have : 0 ≤ |C0| * (1 + 2 * |a|) * |C3| * D := by positivity
            linarith
          gcongr

  obtain ⟨Tm, hTm⟩ : ∃ Tm : ℤ → ℂ → ℂ → ℂ, ∀ n s v, Tm n s v = if n = 0 ∨ v.im ≤ 0 then 0 else
      An n s * (v.im : ℂ) ^ (1 / 2 - s) * Ψ s ((n : ℝ) * v.im) * ee ((n : ℂ) * (v.re : ℂ)) :=
    ⟨_, fun _ _ _ => rfl⟩
  have hT1 : ∀ (n : ℤ) (s v : ℂ), n ≠ 0 → 0 < v.im → Tm n s v =
      An n s * (v.im : ℂ) ^ (1 / 2 - s) * Ψ s ((n : ℝ) * v.im) * ee ((n : ℂ) * (v.re : ℂ)) := by
    intro n s v hn hv
    rw [hTm, if_neg]
    push_neg
    exact ⟨hn, hv⟩
  have hT0 : ∀ (n : ℤ) (s v : ℂ), v.im ≤ 0 → Tm n s v = 0 := by
    intro n s v hv
    rw [hTm, if_pos (Or.inr hv)]
  have hTz : ∀ (s v : ℂ), Tm 0 s v = 0 := by
    intro s v
    rw [hTm, if_pos (Or.inl rfl)]
  have hTd : ∀ (n : ℤ) (v : ℂ), 0 < v.im → DifferentiableOn ℂ (fun s => Tm n s v) (HP (1 / 4)) := by
    intro n v hv
    by_cases hn : n = 0
    · subst hn
      simp only [hTz]
      exact differentiableOn_const _
    · have e : (fun s => Tm n s v) = fun s => An n s * (v.im : ℂ) ^ (1 / 2 - s) *
          Ψ s ((n : ℝ) * v.im) * ee ((n : ℂ) * (v.re : ℂ)) := funext fun s => hT1 n s v hn hv
      have hy : (v.im : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
      rw [e]
      refine DifferentiableOn.mul (DifferentiableOn.mul (DifferentiableOn.mul (hAd n hn) ?_)
        ((hΨd _).mono hsubΨ)) (differentiableOn_const _)
      exact DifferentiableOn.const_cpow ((differentiableOn_const _).sub differentiableOn_id) (Or.inl hy)
  have hTme : ∀ (n : ℤ), ∀ s ∈ HP (1 / 4), Measurable (Tm n s) := by
    intro n s hs
    by_cases hn : n = 0
    · subst hn
      have e : Tm 0 s = fun _ => 0 := funext fun v => hTz s v
      rw [e]
      exact measurable_const
    · have e : Tm n s = fun v => if v.im ≤ 0 then 0 else
          An n s * (v.im : ℂ) ^ (1 / 2 - s) * Ψ s ((n : ℝ) * v.im) * ee ((n : ℂ) * (v.re : ℂ)) :=
        funext fun v => by rw [hTm]; simp [hn]
      rw [e]
      refine Measurable.ite (measurableSet_le Complex.measurable_im measurable_const)
        measurable_const ?_
      refine Measurable.mul (Measurable.mul (Measurable.mul measurable_const ?_) ?_) ?_
      · exact (Complex.measurable_ofReal.comp Complex.measurable_im).pow_const _
      · exact (hΨm s (hsubΨ hs)).comp (measurable_const.mul Complex.measurable_im)
      · unfold ee
        exact Complex.measurable_exp.comp (measurable_const.mul (measurable_const.mul
          (Complex.measurable_ofReal.comp Complex.measurable_re)))
  have hTb : ∀ b' : ℝ, ∃ (K : ℝ) (A : ℕ), 0 ≤ K ∧ ∀ (n : ℤ) (s v : ℂ), 1 / 4 < s.re → s.re ≤ b' →
      0 < v.im → ‖Tm n s v‖ ≤
        K * Real.exp (K * s.im ^ 2) * (v.im ^ A + v.im⁻¹ ^ A) * (1 / (n : ℝ) ^ 2) := by
    intro b'
    obtain ⟨C2, hC2⟩ := hΨb 1 b' one_pos
    obtain ⟨D, hD0, hD⟩ := poly_le_exp 4 (|b'| + 1)
    refine ⟨|C1| * |C2| * D + |C2| + 4, ⌈1 / 2 + |b'| + ((B + 2 : ℕ) : ℝ)⌉₊, by positivity,
      fun n s v hs hsb hv => ?_⟩
    by_cases hn : n = 0
    · subst hn
      rw [hTz]
      simp
    have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.2 hn
    have hN : 0 < |(n : ℝ)| := abs_pos.2 hnR
    have hξ : (n : ℝ) * v.im ≠ 0 := mul_ne_zero hnR hv.ne'
    have hsq := sq_nonneg s.im
    have hsabs : |s.re| ≤ |b'| + 1 := by
      rw [abs_of_pos (by linarith)]
      have := le_abs_self b'
      linarith
    have hP : (1 + ‖s‖) ^ 4 ≤ D * Real.exp (4 * s.im ^ 2) := by
      have := hD s hsabs
      push_cast at this
      exact this
    have n1 : ‖An n s‖ ≤ |C1| * |(n : ℝ)| ^ B * (1 + ‖s‖) ^ 4 := by
      refine (hAb n hn s hs).trans ?_
      have := le_abs_self C1
      gcongr
    have n2 : ‖Ψ s ((n : ℝ) * v.im)‖ ≤
        |C2| * Real.exp (|C2| * s.im ^ 2) / (|(n : ℝ)| * v.im) ^ (B + 2) := by
      refine (hC2 s _ hξ ?_ hsb).trans ?_
      · rw [hBc]; linarith
      · rw [abs_mul, abs_of_pos hv]
        have := le_abs_self C2
        gcongr
    have n3 : ‖(v.im : ℂ) ^ (1 / 2 - s)‖ = v.im ^ (1 / 2 - s.re) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hv]
      simp
    have hexpo : |1 / 2 - s.re - ((B + 2 : ℕ) : ℝ)| ≤
        ((⌈1 / 2 + |b'| + ((B + 2 : ℕ) : ℝ)⌉₊ : ℕ) : ℝ) := by
      refine le_trans ?_ (Nat.le_ceil _)
      have h4 := le_abs_self b'
      rw [hBc]
      rw [abs_le]; constructor <;> linarith
    have hW := rpow_le_add hexpo hv
    rw [Real.rpow_sub hv, Real.rpow_natCast] at hW
    obtain ⟨W, hWd⟩ : ∃ W : ℝ, W = v.im ^ ⌈1 / 2 + |b'| + ((B + 2 : ℕ) : ℝ)⌉₊ +
      v.im⁻¹ ^ ⌈1 / 2 + |b'| + ((B + 2 : ℕ) : ℝ)⌉₊ := ⟨_, rfl⟩
    rw [← hWd] at hW ⊢
    have hW0 : 0 ≤ W := by rw [hWd]; positivity
    have hy0 : 0 ≤ v.im ^ (1 / 2 - s.re) := Real.rpow_nonneg hv.le _
    rw [hT1 n s v hn hv, norm_mul, norm_mul, norm_mul, norm_ee_mul, n3, mul_one]
    calc ‖An n s‖ * v.im ^ (1 / 2 - s.re) * ‖Ψ s ((n : ℝ) * v.im)‖
        ≤ (|C1| * |(n : ℝ)| ^ B * (1 + ‖s‖) ^ 4) * v.im ^ (1 / 2 - s.re) *
          (|C2| * Real.exp (|C2| * s.im ^ 2) / (|(n : ℝ)| * v.im) ^ (B + 2)) := by gcongr
      _ = (|C1| * |C2| * (1 + ‖s‖) ^ 4 * Real.exp (|C2| * s.im ^ 2)) *
          (v.im ^ (1 / 2 - s.re) / v.im ^ (B + 2)) * (1 / (n : ℝ) ^ 2) := by
          rw [← sq_abs (n : ℝ), mul_pow, pow_add |(n : ℝ)|]
          field_simp
      _ ≤ (|C1| * |C2| * (D * Real.exp (4 * s.im ^ 2)) * Real.exp (|C2| * s.im ^ 2)) * W *
          (1 / (n : ℝ) ^ 2) := by gcongr
      _ = (|C1| * |C2| * D) * Real.exp ((4 + |C2|) * s.im ^ 2) * W * (1 / (n : ℝ) ^ 2) := by
          rw [add_mul, Real.exp_add]; ring
      _ ≤ _ := by
          have h5 : |C1| * |C2| * D ≤ |C1| * |C2| * D + |C2| + 4 := by
            have := abs_nonneg C2
            linarith
          have h6 : 4 + |C2| ≤ |C1| * |C2| * D + |C2| + 4 := by
            have : 0 ≤ |C1| * |C2| * D := by positivity
            linarith
          gcongr
  obtain ⟨Es, hEs, hsum, hd, hm, hbd⟩ := assemble Q Tm hQd hQb hTd hTme hT0 hTb
  refine ⟨Es, hd, hm, ?_, hbd⟩
  intro s v hs hv
  have hs4 : 1 / 4 < s.re := by linarith
  have hsHP : s ∈ HP (1 - a - b) := by
    show 1 - a - b < s.re
    linarith
  have hαβ : al k ν s + be k ν s = s + 1 / 2 := by unfold al be; ring
  have hw := (hW1 (al k ν s) (be k ν s) (by rw [hαβ]; simp; linarith)).2
  rw [hαβ] at hw
  have hid := hA0id s hs
  rw [hEs s v hv, hP2 M k ν h2 c s v hs hv, ← tsum_mul_left]
  obtain ⟨g, hgd⟩ : ∃ g : ℤ → ℂ, ∀ n : ℤ, g n = (s - 1) * DirichletCharacter.LFunction (c ^ 2) (2 * s) *
      (Dn c n s * (v.im : ℂ) ^ (1 / 2 - s) * Phi (al k ν s) (be k ν s) ((n : ℝ) * v.im) *
        ee ((n : ℂ) * (v.re : ℂ))) := ⟨_, fun _ => rfl⟩
  have hg : ∀ n : ℤ, n ≠ 0 → g n = Tm n s v := by
    intro n hn
    have hξ : (n : ℝ) * v.im ≠ 0 := mul_ne_zero (Int.cast_ne_zero.2 hn) hv.ne'
    rw [hgd, hT1 n s v hn hv, hAid n hn s hs, hΨid s hsHP _ hξ, hal, hbe]
    ring
  have hg0 : g 0 = Q s * (v.im : ℂ) ^ (1 / 2 - s) := by
    have hee : ee 0 = 1 := by simp [ee]
    have z1 : (((0 : ℤ) : ℝ) * v.im) = 0 := by simp
    have z2 : (((0 : ℤ) : ℂ) * (v.re : ℂ)) = 0 := by simp
    rw [hgd, z1, z2, hee, hQ, mul_one, ← hw]
    have e : A0f s * ((s + 1 / 2 - 1) * Phi (al k ν s) (be k ν s) 0) * (v.im : ℂ) ^ (1 / 2 - s) =
        ((s - 1 / 2) * A0f s) * ((v.im : ℂ) ^ (1 / 2 - s) * Phi (al k ν s) (be k ν s) 0) := by ring
    rw [e, hid]
    ring
  have hgS : Summable g := by
    have e : g = fun n => Tm n s v + if n = 0 then g 0 else 0 := by
      funext n
      by_cases hn : n = 0
      · subst hn; simp [hTz]
      · simp [hn, hg n hn]
    rw [e]
    exact (hsum s v hs4).add (hasSum_ite_eq (0 : ℤ) (g 0)).summable
  have hgE : (fun n : ℤ => (s - 1) * DirichletCharacter.LFunction (c ^ 2) (2 * s) *
      (Dn c n s * (v.im : ℂ) ^ (1 / 2 - s) * Phi (al k ν s) (be k ν s) ((n : ℝ) * v.im) *
        ee ((n : ℂ) * (v.re : ℂ)))) = g := funext fun n => (hgd n).symm
  rw [hgE, hgS.tsum_eq_add_tsum_ite 0, hg0]
  congr 1
  refine tsum_congr fun n => ?_
  by_cases hn : n = 0
  · subst hn; simp [hTz]
  · simp [hn, hg n hn]
end GlobalTheory.CompanionTheory.HalfInt
