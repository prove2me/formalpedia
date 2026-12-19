-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.L1.bumpEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:44:20.452291+00:00
-- url     : https://prove2.me/submissions/4e0ee377-6e6b-4a96-99c7-3a9e9c2f1c3f

import Mathlib
import Definitions.hex_d2.hex_25.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TensSmooth
import Definitions.hex_28.hex_15.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchBump
import Definitions.hex_c5.hex_0a.Def_GroundTheory_AutomorphicForms_CuspidalProjection_OrthogonalProjectionOntoCompSubtypeL
import Definitions.hex_c6.hex_ec.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_BumpEx
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_7b.hex_b3.Thm_GroundTheory_Automorphic_ArchWhittakerC_KT_coe_compr_apply
import Theorems.hex_cf.hex_e5.Thm_GroundTheory_Automorphic_ArchWhittakerC_coe_lE
import Theorems.hex_5e.hex_59.Thm_GroundTheory_Automorphic_ArchWhittakerC_coe_lEi
import Theorems.hex_82.hex_e3.Thm_GroundTheory_Automorphic_ArchWhittakerC_coe_lF
import Theorems.hex_9e.hex_18.Thm_GroundTheory_Automorphic_ArchWhittakerC_coe_lFi
import Theorems.hex_f1.hex_e0.Thm_GroundTheory_Automorphic_ArchWhittakerC_coe_lH
import Theorems.hex_d3.hex_36.Thm_GroundTheory_Automorphic_ArchWhittakerC_coe_lHi
import Theorems.hex_4b.hex_57.Thm_GroundTheory_Automorphic_ArchWhittakerC_coe_lK0
import Theorems.hex_41.hex_81.Thm_GroundTheory_Automorphic_ArchWhittakerC_coe_lK1
import Theorems.hex_2c.hex_02.Thm_GroundTheory_Automorphic_ArchWhittakerC_coe_lZ
import Theorems.hex_84.hex_2f.Thm_GroundTheory_Automorphic_ArchWhittakerC_coe_lZi
import Theorems.hex_57.hex_46.Thm_GroundTheory_Automorphic_ArchWhittakerC_coe_tC
import Theorems.hex_47.hex_04.Thm_GroundTheory_Automorphic_ArchWhittaker_coe_compr_apply
import Theorems.hex_a6.hex_a0.Thm_GroundTheory_Automorphic_ArchWhittaker_wProjL_apply
import Theorems.hex_eb.hex_91.Thm_GroundTheory_Automorphic_AutomorphicForm_CuspidalAutomorphicRepresentation_carrier_ofIrreducible
import Theorems.hex_2f.hex_28.Thm_GroundTheory_Automorphic_AutomorphicForm_CuspidalAutomorphicRepresentation_carrier_ofSummand
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_b9.hex_8a.Thm_GroundTheory_Automorphic_AutomorphicForm_archQuad_smul
import Theorems.hex_3e.hex_b8.Thm_GroundTheory_Automorphic_AutomorphicForm_archQuad_zero
import Theorems.hex_6c.hex_12.Thm_GroundTheory_Automorphic_AutomorphicForm_coe_parGL
import Theorems.hex_10.hex_5e.Thm_GroundTheory_Automorphic_AutomorphicForm_complexCompM_apply
import Theorems.hex_9b.hex_4d.Thm_GroundTheory_Automorphic_AutomorphicForm_complexCompM_archMatOfComps
import Theorems.hex_99.hex_27.Thm_GroundTheory_Automorphic_AutomorphicForm_complexCompM_mem_unitaryGroup
import Theorems.hex_7f.hex_59.Thm_GroundTheory_Automorphic_AutomorphicForm_complexComp_apply
import Theorems.hex_4b.hex_89.Thm_GroundTheory_Automorphic_AutomorphicForm_contDiff_archQuad
import Theorems.hex_7a.hex_b4.Thm_GroundTheory_Automorphic_AutomorphicForm_continuous_archVal
import Theorems.hex_9b.hex_3d.Thm_GroundTheory_Automorphic_AutomorphicForm_continuous_archVal_inv
import Theorems.hex_4d.hex_d5.Thm_GroundTheory_Automorphic_AutomorphicForm_exists_archQuad_lt
import Theorems.hex_e5.hex_3f.Thm_GroundTheory_Automorphic_AutomorphicForm_isClosedEmbedding_archPair
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra
import Theorems.hex_7e.hex_79.Thm_GroundTheory_Automorphic_AutomorphicForm_matHom_apply
import Theorems.hex_c2.hex_17.Thm_GroundTheory_Automorphic_AutomorphicForm_mat_lieStar
import Theorems.hex_ec.hex_33.Thm_GroundTheory_Automorphic_AutomorphicForm_realCompM_apply
import Theorems.hex_bb.hex_50.Thm_GroundTheory_Automorphic_AutomorphicForm_realCompM_archMatOfComps
import Theorems.hex_51.hex_6c.Thm_GroundTheory_Automorphic_AutomorphicForm_realCompM_mem_unitaryGroup
import Theorems.hex_37.hex_21.Thm_GroundTheory_Automorphic_AutomorphicForm_realComp_apply
import Theorems.hex_98.hex_e4.Thm_GroundTheory_Automorphic_BanachRep_comp_apply
import Theorems.hex_78.hex_a6.Thm_GroundTheory_Automorphic_BanachRep_continuous_orbit
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_08.hex_1d.Thm_GroundTheory_Automorphic_CuspidalProjection_ccStar_apply
import Theorems.hex_50.hex_0d.Thm_GroundTheory_Automorphic_CuspidalProjection_inner_integrated_ccToL1
import Theorems.hex_9b.hex_3c.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archConv_apply
import Theorems.hex_79.hex_65.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archGroupEquiv_apply
import Theorems.hex_fd.hex_a6.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archimedeanProjection_apply
import Theorems.hex_52.hex_d1.Thm_GroundTheory_Automorphic_CuspidalSpectrum_finAvg_apply
import Theorems.hex_12.hex_de.Thm_GroundTheory_Automorphic_CuspidalSpectrum_quotFun_mk
import Theorems.hex_1a.hex_7d.Thm_GroundTheory_Automorphic_CuspidalSpectrum_truncInfHom_apply
import Theorems.hex_98.hex_e2.Thm_GroundTheory_Automorphic_GL2Classical_coe_borelGL
import Theorems.hex_0a.hex_57.Thm_GroundTheory_Automorphic_GL2Classical_coe_heckeCusp
import Theorems.hex_8b.hex_d5.Thm_GroundTheory_Automorphic_GL2Classical_coe_heckeModular
import Theorems.hex_20.hex_42.Thm_GroundTheory_Automorphic_GL2Classical_liftEquiv_apply
import Theorems.hex_7c.hex_cf.Thm_GroundTheory_Automorphic_GL2Classical_liftEquiv_symm_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_c7.hex_ab.Thm_GroundTheory_Automorphic_HarishChandra_TopClose_mul
import Theorems.hex_ba.hex_4d.Thm_GroundTheory_Automorphic_HarishChandra_TopClose_pow
import Theorems.hex_2f.hex_f6.Thm_GroundTheory_Automorphic_HarishChandra_TopClose_prod
import Theorems.hex_80.hex_af.Thm_GroundTheory_Automorphic_HarishChandra_canon_zero
import Theorems.hex_42.hex_0c.Thm_GroundTheory_Automorphic_HarishChandra_diagExp_apply
import Theorems.hex_90.hex_86.Thm_GroundTheory_Automorphic_HarishChandra_expand_zero
import Theorems.hex_24.hex_2e.Thm_GroundTheory_Automorphic_HarishChandra_fischer_zero_left
import Theorems.hex_4f.hex_4f.Thm_GroundTheory_Automorphic_HarishChandra_fischer_zero_right
import Theorems.hex_08.hex_45.Thm_GroundTheory_Automorphic_HarishChandra_harishChandraEquiv_apply
import Theorems.hex_1c.hex_4b.Thm_GroundTheory_Automorphic_HarishChandra_hcEmb_X
import Theorems.hex_56.hex_36.Thm_GroundTheory_Automorphic_HarishChandra_hcProj0_apply
import Theorems.hex_5c.hex_ab.Thm_GroundTheory_Automorphic_HarishChandra_iterPd_cons
import Theorems.hex_e4.hex_c7.Thm_GroundTheory_Automorphic_HarishChandra_iterPd_nil
import Theorems.hex_eb.hex_ae.Thm_GroundTheory_Automorphic_HarishChandra_pbw_apply
import Theorems.hex_55.hex_96.Thm_GroundTheory_Automorphic_HarishChandra_word_append
import Theorems.hex_b2.hex_31.Thm_GroundTheory_Automorphic_HarishChandra_word_cons
import Theorems.hex_20.hex_57.Thm_GroundTheory_Automorphic_HarishChandra_word_nil
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_0b.hex_b5.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_const_mul
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_53.hex_7d.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_dualComp
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_52.hex_ca.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightTranslateEnd
import Theorems.hex_ec.hex_67.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_smoothMap
import Theorems.hex_af.hex_4b.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coeffLin_apply
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
import Theorems.hex_e6.hex_d9.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_lieEquiv_apply
import Theorems.hex_af.hex_04.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_comp_left
import Theorems.hex_b8.hex_77.Thm_GroundTheory_Automorphic_IsStrictUpper_mul_left
import Theorems.hex_27.hex_d2.Thm_GroundTheory_Automorphic_IsStrictUpper_mul_right
import Theorems.hex_31.hex_1d.Thm_GroundTheory_Automorphic_IsTraceClass_comp_left
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_e9.hex_a6.Thm_GroundTheory_Automorphic_MultiplicityOne_coe_finProj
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
import Theorems.hex_a1.hex_00.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernelC_apply
import Theorems.hex_e8.hex_2a.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernel_mk
import Theorems.hex_f8.hex_c6.Thm_GroundTheory_Automorphic_RightCosetSpace_rconvCLM_apply
import Theorems.hex_dc.hex_fb.Thm_GroundTheory_Automorphic_RightCosetSpace_rconvQ_mk
import Theorems.hex_da.hex_3b.Thm_GroundTheory_Automorphic_RightCosetSpace_rightRegular_apply
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_4b.hex_02.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_neg
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_0f.hex_95.Thm_GroundTheory_Automorphic_Sobolev_OpBound_neg
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_d4.hex_46.Thm_GroundTheory_Automorphic_Spherical_Bdd_neg
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_56.hex_09.Thm_GroundTheory_Automorphic_UnitaryRep_IsInvariant_topologicalClosure
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_72.hex_ec.Thm_GroundTheory_Automorphic_UnitaryRep_directSum_apply
import Theorems.hex_c9.hex_bd.Thm_GroundTheory_Automorphic_Whittaker_coe_pullL
import Theorems.hex_25.hex_cf.Thm_GroundTheory_Automorphic_Whittaker_sigmaRes_apply
import Theorems.hex_f1.hex_31.Thm_GroundTheory_Automorphic_Whittaker_transl_apply
import Theorems.hex_37.hex_7b.Thm_GroundTheory_Automorphic_altSum_zero
import Theorems.hex_ad.hex_41.Thm_GroundTheory_Automorphic_coe_diagConj
import Theorems.hex_a2.hex_dd.Thm_GroundTheory_Automorphic_coe_diagonalGL
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_e5.hex_41.Thm_GroundTheory_Automorphic_diagUnipotentHomeomorph_apply
import Theorems.hex_7b.hex_d6.Thm_GroundTheory_Automorphic_frobSq_conj
import Theorems.hex_c6.hex_1b.Thm_GroundTheory_Automorphic_frobSq_eq_trace
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_a4.hex_54.Thm_GroundTheory_Automorphic_iwasawaDelta_one
import Theorems.hex_f0.hex_d0.Thm_GroundTheory_Global_AdeleBaseChange_finiteAdeleMap_apply
import Theorems.hex_0e.hex_83.Thm_GroundTheory_Global_AdeleBaseChange_finiteTensorHomeomorph_apply
import Theorems.hex_c5.hex_f3.Thm_GroundTheory_Global_HeckeCharacter_toIdele_diagonal
import Theorems.hex_b7.hex_a6.Thm_GroundTheory_Global_IdeleClassGroup_ideleModule_mk
import Theorems.hex_4c.hex_17.Thm_GroundTheory_Global_IdeleGroup_coe_finiteComponent
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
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
import Theorems.hex_cb.hex_5c.Thm_GroundTheory_Global_InfinitePlace_infiniteAdeleRingMap_apply
import Theorems.hex_de.hex_95.Thm_GroundTheory_Global_InfinitePlace_piPlacesOverEquiv_apply
import Theorems.hex_3f.hex_a2.Thm_GroundTheory_Global_InfinitePlace_tensorInfiniteAdeleRingHomeomorph_apply
import Theorems.hex_d1.hex_8e.Thm_GroundTheory_Global_Modulus_quotientMapCongruenceEquiv_mk
import Theorems.hex_9b.hex_99.Thm_GroundTheory_Global_Modulus_rayClassGroupEquiv_of_real_eq_univ_mk
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_c6.hex_ff.Thm_GroundTheory_Global_SemiLocal_tensorHomeomorph_apply
import Theorems.hex_f8.hex_84.Thm_GroundTheory_Global_adeleRing_mul_fst
import Theorems.hex_18.hex_00.Thm_GroundTheory_Global_adeleRing_mul_snd
import Theorems.hex_91.hex_74.Thm_GroundTheory_Global_coe_circleToUnits
import Theorems.hex_0c.hex_34.Thm_GroundTheory_Global_coe_finiteSingleUnits
import Theorems.hex_17.hex_07.Thm_GroundTheory_Global_coe_integerEquivAdicCompletionIntegers
import Theorems.hex_0d.hex_5b.Thm_GroundTheory_Global_finiteAdeleEval_apply
import Theorems.hex_e2.hex_48.Thm_GroundTheory_Global_finiteAdeleInr_fst
import Theorems.hex_ad.hex_96.Thm_GroundTheory_Global_finiteAdeleInr_snd
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
import Theorems.hex_f4.hex_5f.Thm_GroundTheory_Global_infiniteAdeleInl_fst
import Theorems.hex_d3.hex_d5.Thm_GroundTheory_Global_infiniteAdeleInl_snd
import Theorems.hex_73.hex_db.Thm_GroundTheory_Global_infinitePlaceIncl_snd
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_59.hex_4d.Thm_GroundTheory_LocalField_selfDual_apply
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_82.hex_4c.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleAF___apply_0fa2faffbe47
import Theorems.hex_0f.hex_e2.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleAF___apply_16e664742fa4
import Theorems.hex_90.hex_b7.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleCusp___apply_c87066abd8e3
import Theorems.hex_5a.hex_3a.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleCusp___apply_e8d47a35f116
import Theorems.hex_10.hex_f2.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_07c502f74a67
import Theorems.hex_2f.hex_f6.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_8b9feb6314fb
import Theorems.hex_4d.hex_36.Thm_P2M_GroundTheory_Automorphic_GL2Classical_gl2Complexify___ee27acbff811
import Theorems.hex_22.hex_07.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
import Theorems.hex_44.hex_1d.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
import Theorems.hex_4f.hex_fd.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
import Theorems.hex_59.hex_ff.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a
import Theorems.hex_37.hex_e8.Thm_P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.ArchWhittaker.coe_compr_apply
attribute [local simp] GroundTheory.Automorphic.ArchWhittaker.wProjL_apply
attribute [local simp] GroundTheory.Automorphic.ArchWhittakerC.KT.coe_compr_apply
attribute [local simp] GroundTheory.Automorphic.ArchWhittakerC.coe_lE
attribute [local simp] GroundTheory.Automorphic.ArchWhittakerC.coe_lEi
attribute [local simp] GroundTheory.Automorphic.ArchWhittakerC.coe_lF
attribute [local simp] GroundTheory.Automorphic.ArchWhittakerC.coe_lFi
attribute [local simp] GroundTheory.Automorphic.ArchWhittakerC.coe_lH
attribute [local simp] GroundTheory.Automorphic.ArchWhittakerC.coe_lHi
attribute [local simp] GroundTheory.Automorphic.ArchWhittakerC.coe_lK0
attribute [local simp] GroundTheory.Automorphic.ArchWhittakerC.coe_lK1
attribute [local simp] GroundTheory.Automorphic.ArchWhittakerC.coe_lZ
attribute [local simp] GroundTheory.Automorphic.ArchWhittakerC.coe_lZi
attribute [local simp] GroundTheory.Automorphic.ArchWhittakerC.coe_tC
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.CuspidalAutomorphicRepresentation.carrier_ofIrreducible
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.CuspidalAutomorphicRepresentation.carrier_ofSummand
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.archQuad_zero
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.coe_parGL
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.complexCompM_apply
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.complexCompM_archMatOfComps
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.complexComp_apply
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.matHom_apply
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.mat_lieStar
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.realCompM_apply
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.realCompM_archMatOfComps
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.realComp_apply
attribute [local simp] GroundTheory.Automorphic.BanachRep.comp_apply
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalProjection.ccStar_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.archConv_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.archGroupEquiv_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.archimedeanProjection_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.finAvg_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.quotFun_mk
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.truncInfHom_apply
attribute [local simp] GroundTheory.Automorphic.GL2Classical.coe_borelGL
attribute [local simp] GroundTheory.Automorphic.GL2Classical.coe_heckeCusp
attribute [local simp] GroundTheory.Automorphic.GL2Classical.coe_heckeModular
attribute [local simp] GroundTheory.Automorphic.GL2Classical.liftEquiv_apply
attribute [local simp] GroundTheory.Automorphic.GL2Classical.liftEquiv_symm_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.HarishChandra.canon_zero
attribute [local simp] GroundTheory.Automorphic.HarishChandra.diagExp_apply
attribute [local simp] GroundTheory.Automorphic.HarishChandra.expand_zero
attribute [local simp] GroundTheory.Automorphic.HarishChandra.fischer_zero_left
attribute [local simp] GroundTheory.Automorphic.HarishChandra.fischer_zero_right
attribute [local simp] GroundTheory.Automorphic.HarishChandra.harishChandraEquiv_apply
attribute [local simp] GroundTheory.Automorphic.HarishChandra.hcEmb_X
attribute [local simp] GroundTheory.Automorphic.HarishChandra.hcProj0_apply
attribute [local simp] GroundTheory.Automorphic.HarishChandra.iterPd_cons
attribute [local simp] GroundTheory.Automorphic.HarishChandra.iterPd_nil
attribute [local simp] GroundTheory.Automorphic.HarishChandra.pbw_apply
attribute [local simp] GroundTheory.Automorphic.HarishChandra.word_append
attribute [local simp] GroundTheory.Automorphic.HarishChandra.word_cons
attribute [local simp] GroundTheory.Automorphic.HarishChandra.word_nil
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.AdL_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.Ad_one
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_Ad
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_bracket
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_dualComp
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightDerivEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightTranslateEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_smoothMap
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coeffLin_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.derivLie_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.lieEquiv_apply
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.MultiplicityOne.coe_finProj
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
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.quotientKernelC_apply
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.quotientKernel_mk
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.rconvCLM_apply
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.rconvQ_mk
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.rightRegular_apply
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_convolutionCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_lineDerivCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_sub
attribute [local simp] GroundTheory.Automorphic.Sobolev.dualEquiv_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.coe_restrict_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.directSum_apply
attribute [local simp] GroundTheory.Automorphic.Whittaker.coe_pullL
attribute [local simp] GroundTheory.Automorphic.Whittaker.sigmaRes_apply
attribute [local simp] GroundTheory.Automorphic.Whittaker.transl_apply
attribute [local simp] GroundTheory.Automorphic.altSum_zero
attribute [local simp] GroundTheory.Automorphic.coe_diagConj
attribute [local simp] GroundTheory.Automorphic.coe_diagonalGL
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.diagUnipotentHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
attribute [local simp] GroundTheory.Automorphic.iwasawaDelta_one
attribute [local simp] GroundTheory.Global.AdeleBaseChange.finiteAdeleMap_apply
attribute [local simp] GroundTheory.Global.AdeleBaseChange.finiteTensorHomeomorph_apply
attribute [local simp] GroundTheory.Global.HeckeCharacter.toIdele_diagonal
attribute [local simp] GroundTheory.Global.IdeleClassGroup.ideleModule_mk
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteComponent
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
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
attribute [local simp] GroundTheory.Global.InfinitePlace.infiniteAdeleRingMap_apply
attribute [local simp] GroundTheory.Global.InfinitePlace.piPlacesOverEquiv_apply
attribute [local simp] GroundTheory.Global.InfinitePlace.tensorInfiniteAdeleRingHomeomorph_apply
attribute [local simp] GroundTheory.Global.Modulus.quotientMapCongruenceEquiv_mk
attribute [local simp] GroundTheory.Global.Modulus.rayClassGroupEquiv_of_real_eq_univ_mk
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.SemiLocal.tensorHomeomorph_apply
attribute [local simp] GroundTheory.Global.adeleRing_mul_fst
attribute [local simp] GroundTheory.Global.adeleRing_mul_snd
attribute [local simp] GroundTheory.Global.coe_circleToUnits
attribute [local simp] GroundTheory.Global.coe_finiteSingleUnits
attribute [local simp] GroundTheory.Global.coe_integerEquivAdicCompletionIntegers
attribute [local simp] GroundTheory.Global.finiteAdeleEval_apply
attribute [local simp] GroundTheory.Global.finiteAdeleInr_fst
attribute [local simp] GroundTheory.Global.finiteAdeleInr_snd
attribute [local simp] GroundTheory.Global.finiteAdeleSingleAdd_apply_self
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_fst
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_snd
attribute [local simp] GroundTheory.Global.infinitePlaceIncl_snd
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.selfDual_apply
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleAF___apply_0fa2faffbe47
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleAF___apply_16e664742fa4
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleCusp___apply_c87066abd8e3
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleCusp___apply_e8d47a35f116
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_07c502f74a67
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_8b9feb6314fb
attribute [local simp] P2M_GroundTheory_Automorphic_GL2Classical_gl2Complexify___ee27acbff811
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a
attribute [local simp] P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7


section
noncomputable section
open MeasureTheory NumberField Topology
open GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open scoped InnerProductSpace ComplexConjugate ContDiff Matrix
namespace UpperTheory.ConvolutionTheory.L1
private theorem frob_left {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {U : Matrix (Fin n) (Fin n) 𝕜}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) 𝕜) (M : Matrix (Fin n) (Fin n) 𝕜) :
    frobSq (U * M) = frobSq M := by
  apply RCLike.ofReal_injective (K := 𝕜)
  have h1 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.1 hU
  rw [Matrix.star_eq_conjTranspose] at h1
  rw [frobSq_eq_trace, frobSq_eq_trace, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Uᴴ, h1, Matrix.one_mul]
private theorem frob_right {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {U : Matrix (Fin n) (Fin n) 𝕜}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) 𝕜) (M : Matrix (Fin n) (Fin n) 𝕜) :
    frobSq (M * U) = frobSq M := by
  have h1 : U * star U = 1 := Matrix.mem_unitaryGroup_iff.1 hU
  have h2 := frobSq_conj hU (M * U)
  rw [Matrix.mul_assoc U, Matrix.mul_assoc M, h1, Matrix.mul_one] at h2
  rw [← h2, frob_left hU]
section
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
private theorem quad_left {k : archGroup K n} (hk : k ∈ archCompact K n) (X : ArchMatrix K n) :
    archQuad (archVal k * X) = archQuad X := by
  simp only [archQuad, map_mul, frob_left (realCompM_mem_unitaryGroup hk _),
    frob_left (complexCompM_mem_unitaryGroup hk _)]
private theorem quad_right {k : archGroup K n} (hk : k ∈ archCompact K n) (X : ArchMatrix K n) :
    archQuad (X * archVal k) = archQuad X := by
  simp only [archQuad, map_mul, frob_right (realCompM_mem_unitaryGroup hk _),
    frob_right (complexCompM_mem_unitaryGroup hk _)]
private theorem quad_bound (R : ℝ) : ∃ D : ℝ, ∀ X : ArchMatrix K n, archQuad X < R → ‖X‖ ≤ D := by
  obtain ⟨m, hm, hmδ⟩ := exists_archQuad_lt (K := K) (n := n) one_pos
  set R' := max R 1
  have hR' : 0 < R' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set t : ℝ := Real.sqrt (m / (2 * R'))
  have ht : 0 < t := Real.sqrt_pos.2 (by positivity)
  have ht2 : t ^ 2 = m / (2 * R') := Real.sq_sqrt (by positivity)
  refine ⟨1 / t, fun X hX => ?_⟩
  have h1 : archQuad (t • X) < m := by
    rw [archQuad_smul, ht2]
    have h2 : archQuad X < R' := lt_of_lt_of_le hX (le_max_left _ _)
    have h3 : m / (2 * R') * archQuad X ≤ m / (2 * R') * R' :=
      mul_le_mul_of_nonneg_left h2.le (by positivity)
    have h4 : m / (2 * R') * R' = m / 2 := by field_simp
    linarith
  have h2 := hmδ _ h1
  rw [_root_.norm_smul, Real.norm_eq_abs, abs_of_pos ht] at h2
  rw [le_div_iff₀ ht]
  linarith
private theorem exists_cut : ∃ c : archGroup K n → ℝ, (∀ a, 0 ≤ c a) ∧ c 1 ≠ 0 ∧ Continuous c ∧ HasCompactSupport c ∧
    (∀ k ∈ archCompact K n, ∀ a, c (k * a) = c a) ∧
    ∀ g, ContDiff ℝ ∞ (fun Y : archLie K n => c (g * (isExpLieAlgebra K n).expG Y)) := by
  set R : ℝ := |archQuad (1 : ArchMatrix K n)| + 1 with hR
  have hR0 : 0 < R := by positivity
  set β : ContDiffBump (0 : ℝ) := ⟨R, R + 1, hR0, by linarith⟩
  have hβ0 : ∀ x : ℝ, β x ≠ 0 → x < R + 1 := by
    intro x hx
    have : x ∈ Function.support β := hx
    rw [β.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at this
    exact lt_of_le_of_lt (le_abs_self x) this
  set c : archGroup K n → ℝ := fun a => β (archQuad (archVal a)) * β (archQuad (archVal a⁻¹)) with hc
  have hsm : ∀ g, ContDiff ℝ ∞ (fun Y : archLie K n => c (g * (isExpLieAlgebra K n).expG Y)) := by
    intro g
    have e : (fun Y : archLie K n => c (g * (isExpLieAlgebra K n).expG Y)) = fun Y : archLie K n =>
        β (archQuad (archVal g * NormedSpace.exp (Y : ArchMatrix K n))) *
          β (archQuad (NormedSpace.exp (-(Y : ArchMatrix K n)) * archVal g⁻¹)) := by
      funext Y
      simp only [hc, archVal, _root_.mul_inv_rev, Subgroup.coe_mul, Units.val_mul,
        ← IsExpLieAlgebra.expG_neg, IsExpLieAlgebra.coe_expG]
      rfl
    rw [e]
    have hY : ContDiff ℝ ∞ (fun Y : archLie K n => (Y : ArchMatrix K n)) :=
      (Submodule.subtypeL (archLie K n)).contDiff
    have hexp : ContDiff ℝ ∞ (NormedSpace.exp : ArchMatrix K n → ArchMatrix K n) :=
      contDiff_exp ℝ _
    have hq : ContDiff ℝ ∞ (archQuad : ArchMatrix K n → ℝ) := contDiff_archQuad.of_le le_top
    refine ContDiff.mul ?_ ?_
    · exact β.contDiff.comp (hq.comp (contDiff_const.mul (hexp.comp hY)))
    · exact β.contDiff.comp (hq.comp ((hexp.comp hY.neg).mul contDiff_const))
  have hqc : Continuous (archQuad : ArchMatrix K n → ℝ) := (contDiff_archQuad (K := K) (n := n)).continuous
  have hcont : Continuous c :=
    (β.continuous.comp (hqc.comp continuous_archVal)).mul
      (β.continuous.comp (hqc.comp continuous_archVal_inv))
  refine ⟨c, fun a => mul_nonneg β.nonneg β.nonneg, ?_, hcont, ?_, ?_, hsm⟩
  · have h0 : β (archQuad (1 : ArchMatrix K n)) = 1 :=
      β.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
        show _ ≤ R
        linarith)
    simp only [hc, inv_one, archVal, OneMemClass.coe_one, Units.val_one, h0, mul_one]
    exact one_ne_zero
  · obtain ⟨D, hD⟩ := quad_bound (K := K) (n := n) (R + 1)
    set C : Set (ArchMatrix K n × (ArchMatrix K n)ᵐᵒᵖ) :=
      Metric.closedBall 0 D ×ˢ (MulOpposite.op '' Metric.closedBall 0 D)
    have hC : IsCompact C := (isCompact_closedBall _ _).prod
      ((isCompact_closedBall _ _).image MulOpposite.continuous_op)
    refine HasCompactSupport.intro (isClosedEmbedding_archPair.isCompact_preimage hC) fun a ha => ?_
    by_contra h0
    have h1 : β (archQuad (archVal a)) ≠ 0 := left_ne_zero_of_mul h0
    have h2 : β (archQuad (archVal a⁻¹)) ≠ 0 := right_ne_zero_of_mul h0
    refine ha ⟨Metric.mem_closedBall.2 ?_, ⟨archVal a⁻¹, Metric.mem_closedBall.2 ?_, rfl⟩⟩
    · rw [dist_zero_right]; exact hD _ (hβ0 _ h1)
    · rw [dist_zero_right]; exact hD _ (hβ0 _ h2)
  · intro k hk a
    have e1 : archVal (k * a) = archVal k * archVal a := rfl
    have e2 : archVal (k * a)⁻¹ = archVal a⁻¹ * archVal k⁻¹ := by
      rw [_root_.mul_inv_rev]; rfl
    simp only [hc, e1, e2, quad_left hk, quad_right (inv_mem hk)]
private theorem Good.cont {P : archGroup K n → ℂ} (h : Good P) : Continuous P := by
  letI := (isExpLieAlgebra K n).chartedSpace
  exact ContMDiff.continuous h.1
private theorem coord_mul {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ (ArchMatrix K n)) (i : ι)
    (a x : ArchMatrix K n) : b.coord i (a * x) = ∑ j, b.coord j x * b.coord i (a * b j) := by
  let L : ArchMatrix K n →ₗ[ℝ] ℝ := (b.coord i).comp (LinearMap.mulLeft ℝ a)
  have h : L x = ∑ j, b.repr x j • L (b j) := by
    conv_lhs => rw [← b.sum_repr x]
    rw [map_sum]
    simp only [map_smul]
  exact h
private theorem good_coord {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ (ArchMatrix K n)) (i : ι) :
    Good (fun g : archGroup K n => ((b.coord i (archVal g) : ℝ) : ℂ)) := by
  refine ⟨?_, Submodule.span ℂ (Set.range fun (j : ι) (g : archGroup K n) =>
    ((b.coord j (archVal g) : ℝ) : ℂ)), Submodule.fg_span (Set.finite_range _), fun k => ?_⟩
  · rw [IsExpLieAlgebra.isSmoothFun_iff]
    intro g
    have e : (fun Y : archLie K n => ((b.coord i (archVal (g * (isExpLieAlgebra K n).expG Y)) : ℝ) : ℂ)) =
        fun Y : archLie K n => ((b.coord i (archVal g * NormedSpace.exp (Y : ArchMatrix K n)) : ℝ) : ℂ) := by
      funext Y
      simp only [archVal, Subgroup.coe_mul, Units.val_mul, IsExpLieAlgebra.coe_expG]
    rw [e]
    have hY : ContDiff ℝ ∞ (fun Y : archLie K n => (Y : ArchMatrix K n)) :=
      (Submodule.subtypeL (archLie K n)).contDiff
    have hexp : ContDiff ℝ ∞ (NormedSpace.exp : ArchMatrix K n → ArchMatrix K n) :=
      contDiff_exp ℝ _
    exact Complex.ofRealCLM.contDiff.comp ((LinearMap.toContinuousLinearMap (b.coord i)).contDiff.comp
      (contDiff_const.mul (hexp.comp hY)))
  · have e : (fun g : archGroup K n => ((b.coord i (archVal ((k : archGroup K n) * g)) : ℝ) : ℂ)) =
        ∑ j, ((b.coord i (archVal (k : archGroup K n) * b j) : ℝ) : ℂ) •
          fun g : archGroup K n => ((b.coord j (archVal g) : ℝ) : ℂ) := by
      funext g
      have e1 : archVal ((k : archGroup K n) * g) = archVal (k : archGroup K n) * archVal g := rfl
      rw [e1, coord_mul b i]
      simp [Finset.sum_apply, mul_comm]
    rw [e]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
private theorem exists_good_near {C : Set (archGroup K n)} (hC : IsCompact C) (f : archGroup K n → ℂ)
    (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : archGroup K n → ℂ, Good P ∧ ∀ x ∈ C, ‖P x - f x‖ < ε := by
  haveI : CompactSpace C := isCompact_iff_compactSpace.1 hC
  set b := Module.finBasis ℝ (ArchMatrix K n)
  have hsep : (polS C).SeparatesPoints := by
    intro x y hxy
    obtain ⟨i, hi⟩ : ∃ i, b.coord i (archVal (x : archGroup K n)) ≠ b.coord i (archVal (y : archGroup K n)) := by
      by_contra hall
      push_neg at hall
      refine hxy (Subtype.ext (Subtype.ext (Units.ext (b.ext_elem fun i => ?_))))
      exact hall i
    have hG := good_coord b i
    refine ⟨_, ⟨⟨fun x : C => ((b.coord i (archVal (x : archGroup K n)) : ℝ) : ℂ),
      hG.cont.comp continuous_subtype_val⟩, ⟨_, hG, fun x => rfl⟩, rfl⟩, ?_⟩
    simpa using hi
  have htop := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints (polS C) hsep
  set f' : C(C, ℂ) := ⟨fun x => f x, hf.comp continuous_subtype_val⟩
  have hmem : f' ∈ ((polS C).topologicalClosure : Set C(C, ℂ)) := by rw [htop]; trivial
  rw [StarSubalgebra.topologicalClosure_coe, Metric.mem_closure_iff] at hmem
  obtain ⟨s, ⟨P, hP, hs⟩, hd⟩ := hmem ε hε
  refine ⟨P, hP, fun x hx => ?_⟩
  have h1 := ContinuousMap.dist_apply_le_dist (f := f') (g := s) (⟨x, hx⟩ : C)
  have h2 : dist (f' ⟨x, hx⟩) (s ⟨x, hx⟩) = ‖P x - f x‖ := by
    rw [dist_comm, dist_eq_norm, hs]; rfl
  linarith
end
end UpperTheory.ConvolutionTheory.L1
open UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.L1
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Topology
open GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open scoped InnerProductSpace ComplexConjugate ContDiff Matrix
open UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.L1
namespace UpperTheory.ConvolutionTheory.L1
theorem _root_.solution :
    UpperTheory.ConvolutionTheory.L1.BumpEx := by
  intro K _ _ n ν _ H _ _ _ π v hv
  obtain ⟨c, hc0, hc1, hcc, hcs, hcK, hcsm⟩ := exists_cut (K := K) (n := n)
  set F : archGroup K n → ℂ := fun g => ⟪v, π g v⟫_ℂ with hFdef
  have hF : Continuous F := continuous_const.inner (π.continuous_orbit v)
  have hF1 : F 1 ≠ 0 := by
    simp [hFdef, hv]

  have hcG : Good (fun g : archGroup K n => ((c g : ℝ) : ℂ)) := by
    refine ⟨?_, Submodule.span ℂ {fun g => ((c g : ℝ) : ℂ)}, Submodule.fg_span_singleton _, fun k => ?_⟩
    · rw [IsExpLieAlgebra.isSmoothFun_iff]
      exact fun g => Complex.ofRealCLM.contDiff.comp (hcsm g)
    · have e : (fun g => ((c ((k : archGroup K n) * g) : ℝ) : ℂ)) = fun g => ((c g : ℝ) : ℂ) := by
        funext g; rw [hcK _ k.2]
      rw [e]
      exact Submodule.mem_span_singleton_self _
  set w : archGroup K n → ℝ := fun g => c g * ‖F g‖ ^ 2 with hwdef
  have hwc : Continuous w := hcc.mul (hF.norm.pow 2)
  have hws : HasCompactSupport w := hcs.mul_right
  have hJ : 0 < ∫ g, w g ∂ν := hwc.integral_pos_of_hasCompactSupport_nonneg_nonzero hws
    (fun g => mul_nonneg (hc0 g) (by positivity)) (x := 1)
    (mul_ne_zero hc1 (pow_ne_zero 2 (norm_ne_zero_iff.2 hF1)))
  set J := ∫ g, w g ∂ν
  set m : archGroup K n → ℝ := fun g => c g * ‖F g‖ with hmdef
  have hmc : Continuous m := hcc.mul hF.norm
  have hms : HasCompactSupport m := hcs.mul_right
  have hmi : Integrable m ν := hmc.integrable_of_hasCompactSupport hms
  set M := ∫ g, m g ∂ν
  have hM : 0 ≤ M := integral_nonneg fun g => mul_nonneg (hc0 g) (norm_nonneg _)
  set ε : ℝ := J / (2 * (M + 1)) with hεdef
  have hε : 0 < ε := by positivity
  have hεM : ε * M < J := by
    have h1 : ε * (M + 1) = J / 2 := by rw [hεdef]; field_simp
    nlinarith
  obtain ⟨P, hP, hPε⟩ := exists_good_near (K := K) (n := n) hcs.isCompact (fun g => conj (F g))
    (Complex.continuous_conj.comp hF) hε
  have hPc := hP.cont

  set I : ℂ := ∫ g, P g * (c g : ℂ) * F g ∂ν with hIdef
  have hI : I ≠ 0 := by
    intro h0
    have hi1 : Integrable (fun g => P g * (c g : ℂ) * F g) ν :=
      ((hPc.mul (Complex.continuous_ofReal.comp hcc)).mul hF).integrable_of_hasCompactSupport
        ((hcs.comp_left Complex.ofReal_zero).mul_left.mul_right)
    have hi2 : Integrable (fun g => ((w g : ℝ) : ℂ)) ν :=
      (hwc.integrable_of_hasCompactSupport hws).ofReal
    have h1 : ‖I - (J : ℂ)‖ ≤ ε * M := by
      have e : I - (J : ℂ) = ∫ g, (P g * (c g : ℂ) * F g - ((w g : ℝ) : ℂ)) ∂ν := by
        rw [integral_sub hi1 hi2, integral_complex_ofReal]
      rw [e, ← integral_const_mul]
      refine norm_integral_le_of_norm_le (hmi.const_mul ε) (Filter.Eventually.of_forall fun g => ?_)
      have e2 : P g * (c g : ℂ) * F g - ((w g : ℝ) : ℂ) = (P g - conj (F g)) * (c g : ℂ) * F g := by
        have e3 : conj (F g) * F g = ((‖F g‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.conj_mul']; push_cast; rfl
        simp only [hwdef]
        push_cast at e3 ⊢
        linear_combination (c g : ℂ) * e3
      rw [e2, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc0 g)]
      by_cases hg : g ∈ tsupport c
      · have := (hPε g hg).le
        simp only [hmdef]
        have h3 : 0 ≤ c g * ‖F g‖ := mul_nonneg (hc0 g) (norm_nonneg _)
        nlinarith
      · have : c g = 0 := image_eq_zero_of_notMem_tsupport hg
        simp [hmdef, this]
    rw [h0, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hJ] at h1
    linarith

  set B : ℝ := ∫ g, ‖P g * (c g : ℂ)‖ ∂ν with hBdef
  have hB : 0 ≤ B := integral_nonneg fun g => norm_nonneg _
  set t : ℝ := (1 + B)⁻¹ with htdef
  have ht : 0 < t := by positivity
  have hQ : Good (fun g => (t : ℂ) * (P g * (c g : ℂ))) := (Good.const (t : ℂ)).mul (hP.mul hcG)
  have hQs : HasCompactSupport (fun g => (t : ℂ) * (P g * (c g : ℂ))) :=
    ((hcs.comp_left Complex.ofReal_zero).mul_left).mul_left
  let b : TI K n := ⟨⟨fun g => (t : ℂ) * (P g * (c g : ℂ)), hQ.cont⟩, hQs⟩
  have hb : ∀ g, b g = (t : ℂ) * (P g * (c g : ℂ)) := fun g => rfl
  refine ⟨b, hQ.1, ?_, ?_, fun h0 => ?_⟩
  · obtain ⟨W, hW, hk⟩ := hQ.2
    haveI : FiniteDimensional ℂ W := Module.Finite.iff_fg.2 hW
    refine Submodule.finiteDimensional_of_le (S₂ := W) (Submodule.span_le.2 ?_)
    rintro _ ⟨k, rfl⟩
    exact hk k
  · have e : (fun g => ‖b g‖) = fun g => t * ‖P g * (c g : ℂ)‖ := by
      funext g
      rw [hb, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    rw [e, integral_const_mul, htdef, inv_mul_le_iff₀ (by positivity)]
    linarith
  · have hin := CuspidalProjection.inner_integrated_ccToL1 ν π b v v
    have hz : ⟪v, π.integrated ν (UnitaryRep.ccToL1 ν b) v⟫_ℂ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, h0,
        inner_zero_left]
    have e : (fun g => b g * ⟪v, π g v⟫_ℂ) = fun g => (t : ℂ) * (P g * (c g : ℂ) * F g) := by
      funext g
      rw [hb, mul_assoc]
    rw [hz, e, integral_const_mul] at hin
    exact (mul_ne_zero (Complex.ofReal_ne_zero.2 ht.ne') hI) hin.symm
end UpperTheory.ConvolutionTheory.L1
