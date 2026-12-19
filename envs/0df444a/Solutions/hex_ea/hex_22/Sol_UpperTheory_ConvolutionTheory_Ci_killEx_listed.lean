-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.Ci.killEx_listed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:48:31.595252+00:00
-- url     : https://prove2.me/submissions/3f8053b8-b4ee-4add-9eb7-14c836ed29ef

import Definitions.hex_99.hex_c5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockEvaluation_TruncSpec
import Definitions.hex_d9.hex_38.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_KillLiftSingle
import Definitions.hex_97.hex_13.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_LiftSingleAlt
import Definitions.hex_f1.hex_66.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_SubEqZeroIff
import Definitions.hex_97.hex_27.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_Points
import Definitions.hex_9d.hex_2b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_PermOf
import Definitions.hex_8e.hex_9a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockEvaluation_KillEx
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
import Theorems.hex_6c.hex_12.Thm_GroundTheory_Automorphic_AutomorphicForm_coe_parGL
import Theorems.hex_10.hex_5e.Thm_GroundTheory_Automorphic_AutomorphicForm_complexCompM_apply
import Theorems.hex_9b.hex_4d.Thm_GroundTheory_Automorphic_AutomorphicForm_complexCompM_archMatOfComps
import Theorems.hex_7f.hex_59.Thm_GroundTheory_Automorphic_AutomorphicForm_complexComp_apply
import Theorems.hex_7e.hex_79.Thm_GroundTheory_Automorphic_AutomorphicForm_matHom_apply
import Theorems.hex_c2.hex_17.Thm_GroundTheory_Automorphic_AutomorphicForm_mat_lieStar
import Theorems.hex_ec.hex_33.Thm_GroundTheory_Automorphic_AutomorphicForm_realCompM_apply
import Theorems.hex_bb.hex_50.Thm_GroundTheory_Automorphic_AutomorphicForm_realCompM_archMatOfComps
import Theorems.hex_37.hex_21.Thm_GroundTheory_Automorphic_AutomorphicForm_realComp_apply
import Theorems.hex_98.hex_e4.Thm_GroundTheory_Automorphic_BanachRep_comp_apply
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_08.hex_1d.Thm_GroundTheory_Automorphic_CuspidalProjection_ccStar_apply
import Theorems.hex_83.hex_27.Thm_GroundTheory_Automorphic_CuspidalSpectrum_IsContRep_unique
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
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_53.hex_7d.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_dualComp
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_52.hex_ca.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightTranslateEnd
import Theorems.hex_ec.hex_67.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_smoothMap
import Theorems.hex_af.hex_4b.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coeffLin_apply
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
import Theorems.hex_e6.hex_d9.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_lieEquiv_apply
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_e9.hex_a6.Thm_GroundTheory_Automorphic_MultiplicityOne_coe_finProj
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
import Theorems.hex_0c.hex_63.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_sum
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_c1.hex_3f.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_sum
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_1f.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_OpBound_sum
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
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
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_a4.hex_54.Thm_GroundTheory_Automorphic_iwasawaDelta_one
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
import Theorems.hex_d1.hex_8e.Thm_GroundTheory_Global_Modulus_quotientMapCongruenceEquiv_mk
import Theorems.hex_9b.hex_99.Thm_GroundTheory_Global_Modulus_rayClassGroupEquiv_of_real_eq_univ_mk
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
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
import Theorems.hex_75.hex_a1.Thm_UpperTheory_ConvolutionTheory_FX_killing0
import Theorems.hex_c4.hex_7d.Thm_UpperTheory_ConvolutionTheory_FX_perm_of_esymm
import Theorems.hex_88.hex_06.Thm_UpperTheory_ConvolutionTheory_FX_sub_eq_zero_iff
import Theorems.hex_f6.hex_7d.Thm_UpperTheory_ConvolutionTheory_FX_subst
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
attribute [local simp] GroundTheory.Global.Modulus.quotientMapCongruenceEquiv_mk
attribute [local simp] GroundTheory.Global.Modulus.rayClassGroupEquiv_of_real_eq_univ_mk
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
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


section
open MeasureTheory NumberField IsDedekindDomain MvPolynomial Filter Topology UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.Ci
noncomputable section
namespace UpperTheory.ConvolutionTheory.Ci
open PositivityTheory.Rg.Fx UpperTheory.ConvolutionTheory.FX
private theorem ke_esymm_map {R A : Type} [CommRing R] [CommRing A] (f : R →+* A) (s : Multiset R) (k : ℕ) :
    f (s.esymm k) = (s.map f).esymm k := by
  simp only [Multiset.esymm, map_multiset_sum, Multiset.powersetCard_map, Multiset.map_map, Function.comp_def,
    map_multiset_prod]
private theorem ke_ext {n : ℕ} (s t : Multiset ℂ) (hs : s.card = n) (ht : t.card = n)
    (h : ∀ i : Fin n, s.esymm (i + 1) = t.esymm (i + 1)) : s = t := by
  have he : ∀ k, k ≤ n → s.esymm k = t.esymm k := by
    intro k hk
    rcases k with _ | k
    · simp [Multiset.esymm]
    · exact h ⟨k, hk⟩
  have hp : (s.map fun a => Polynomial.X - Polynomial.C a).prod
      = (t.map fun a => Polynomial.X - Polynomial.C a).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, hs, ht]
    refine Finset.sum_congr rfl ?_
    intro j hj
    rw [he j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  have := congrArg Polynomial.roots hp
  rwa [Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at this
private theorem ke_perm {n : ℕ} (x y : Fin n → ℂ) (h : Finset.univ.val.map x = Finset.univ.val.map y) :
    ∃ w : Equiv.Perm (Fin n), y = x ∘ w := by
  refine (perm_of_esymm n x y).1 fun i => ?_
  have e : ∀ z : Fin n → ℂ, eval z (esymm (Fin n) ℂ (i + 1)) = (Finset.univ.val.map z).esymm (i + 1) := fun z =>
    MvPolynomial.aeval_esymm_eq_multiset_esymm (Fin n) ℂ (i + 1) z
  rw [e, e, h]
private theorem ke_evK_ren {ι κ : Type} [Fintype ι] [DecidableEq ι] (δ : ι → ι) (Λ : ι → ℂ) (h : κ → ℂ)
    (G : KF ι κ) : evK Λ h (map (ren δ) G) = evK (Λ ∘ δ) h G := by
  have : (ev Λ).comp (ren δ) = ev (Λ ∘ δ) := RingHom.ext fun f => by
    rw [RingHom.comp_apply, ren, (subst ι ι _ _ f).1]
    congr 2
    funext i
    simp [apply_ite]
  rw [evK, evK, coe_eval₂Hom, coe_eval₂Hom, eval₂_map, this]
private theorem ke_enum {n r : ℕ} (d : Fin r → ℕ) (hd : ∀ i, 0 < d i) (hs : ∑ i, d i = n) :
    ∃ blk : Fin n → Fin r, Function.Surjective blk ∧ ∀ M : Fin r → Multiset ℂ, (∀ i, (M i).card = d i) →
      ∃ x : Fin n → ℂ, ∀ g : Fin r → ℂ → ℂ, ∑ i, (M i).map (g i) = Finset.univ.val.map fun a => g (blk a) (x a) := by
  subst hs
  let e : (Σ i, Fin (d i)) ≃ Fin (∑ i, d i) := finSigmaFinEquiv
  refine ⟨fun a => (e.symm a).1, fun l => ⟨e ⟨l, ⟨0, hd l⟩⟩, by simp⟩, fun M hM => ?_⟩
  have h1 : ∀ i, ∃ y : Fin (d i) → ℂ, M i = Finset.univ.val.map y := by
    intro i
    have := hM i
    induction' h : M i using Quotient.inductionOn with l
    rw [h] at this
    have hl : l.length = d i := this
    refine ⟨fun a => l.get (a.cast hl.symm), ?_⟩
    rw [Fin.univ_val_map]
    congr 1
    apply List.ext_get (by simp [hl])
    intro k h1 h2
    simp
  choose y hy using h1
  refine ⟨fun a => y (e.symm a).1 (e.symm a).2, fun g => ?_⟩
  have h2 : (Finset.univ.val.map fun a => g (e.symm a).1 (y (e.symm a).1 (e.symm a).2)) =
      Finset.univ.val.map fun p : (Σ i, Fin (d i)) => g p.1 (y p.1 p.2) := by
    rw [← Multiset.map_univ_val_equiv e.symm, Multiset.map_map]
    rfl
  have h3 : ∀ (α : Type) [Fintype α] (f : α → ℂ), Finset.univ.val.map f = ∑ a, {f a} := by
    intro α _ f
    rw [← Finset.sum_multiset_singleton, ← Multiset.coe_mapAddMonoidHom, map_sum]
    simp
  rw [h2, h3, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hy, Multiset.map_map, h3]
  rfl
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
private theorem ke_datum [IsTotallyComplex K] (hP : ParEx) (S : Set (Pl K)) (b : Datum K n) (hb : ∃ Λ t, b.Pt S Λ t) :
    ∃ a : AF K n, ∀ Λ t, b.Pt S Λ t ↔ a.Pt S Λ t := by
  classical
  obtain ⟨-, -, -, m, B, hAt, -⟩ := hb
  obtain ⟨blk, hsurj, hblk⟩ := ke_enum b.d b.pos b.sum
  choose x hx using fun τ => hblk (fun i => m i τ) fun i => ((hAt i).1 τ).1
  have hB : ∀ w, ∃ y : Fin n → ℂ, w ∉ S → ∀ g : Fin b.r → ℂ → ℂ,
      ∑ i, (B i w).map (g i) = Finset.univ.val.map fun a => g (blk a) (y a) := by
    intro w
    by_cases hw : w ∈ S
    · exact ⟨0, fun h => absurd hw h⟩
    · obtain ⟨y, hy⟩ := hblk (fun i => B i w) fun i => ((hAt i).2 w hw).1
      exact ⟨y, fun _ => hy⟩
  choose y hy using hB
  have hq : ∀ (w : Pl K) (z : ℂ), (Ideal.absNorm w.asIdeal : ℂ) ^ (-z) =
      Complex.exp (((-Real.log (Ideal.absNorm w.asIdeal) : ℝ) : ℂ) * z) := by
    intro w z
    have : (Ideal.absNorm w.asIdeal : ℂ) ≠ 0 := by
      rw [Nat.cast_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]
      exact w.ne_bot
    rw [Complex.cpow_def_of_ne_zero this, Complex.ofReal_neg, Complex.natCast_log]
    congr 1
    ring
  refine ⟨⟨b.r, blk, hsurj, fun p => x p.1 p.2, fun p => y p.1 p.2, fun w => -Real.log (Ideal.absNorm w.asIdeal)⟩,
    fun Λ t => ⟨?_, ?_⟩⟩
  · rintro ⟨lam, m', B', hAt', h1, h2⟩
    have hm : ∀ i τ, m' i τ = m i τ := fun i τ =>
      ((hP K (b.d i) (b.pos i) (b.μ i) (b.V i) (b.summand i)).1 τ).unique ((hAt' i).1 τ) ((hAt i).1 τ)
    have hB : ∀ i, ∀ w ∉ S, B' i w = B i w := fun i w hw =>
      ((hP K (b.d i) (b.pos i) (b.μ i) (b.V i) (b.summand i)).2.1 w ((hAt i).2 w hw).2.1).unique
        ((hAt' i).2 w hw) ((hAt i).2 w hw)
    refine ⟨lam, fun τ => ?_, fun w hw => ?_⟩
    · rw [h1]
      simp only [hm]
      exact hx τ fun i z => z + lam i
    · rw [h2 w hw]
      simp only [hB _ w hw, hq]
      exact hy w hw fun i z => z * Complex.exp (_ * lam i)
  · rintro ⟨lam, h1, h2⟩
    refine ⟨lam, m, B, hAt, fun τ => ?_, fun w hw => ?_⟩
    · rw [h1]
      exact (hx τ fun i z => z + lam i).symm
    · rw [h2 w hw]
      simp only [hq]
      exact (hy w hw fun i z => z * Complex.exp (_ * lam i)).symm
private theorem ke_bc {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (SE : Set (Pl E)) (SF : Set (Pl F)) (hS : ∀ w : Pl E, w ∈ SE ↔ w.under (𝓞 F) ∈ SF) (a : AF F n) :
    ∃ a' : AF E n, ∀ Λ t, a'.Pt SE Λ t ↔ ∃ Λ' t', a.Pt SF Λ' t' ∧ Λ = bcInf Λ' ∧ ∀ w ∉ SE, t w = bcSat t' w := by
  refine ⟨⟨a.r, a.blk, a.surj, fun p => a.Λ (p.1.comp (algebraMap F E), p.2),
    fun p => a.β (p.1.under (𝓞 F), p.2) ^ resDeg F p.1, fun w => resDeg F w * a.c (w.under (𝓞 F))⟩, fun Λ t => ?_⟩
  have key : ∀ (lam : Fin a.r → ℂ) (w : Pl E),
      (Finset.univ.val.map fun i => a.β (w.under (𝓞 F), i) * Complex.exp (a.c (w.under (𝓞 F)) * lam (a.blk i))).map
        (· ^ resDeg F w) = Finset.univ.val.map fun i => a.β (w.under (𝓞 F), i) ^ resDeg F w *
          Complex.exp (((resDeg F w * a.c (w.under (𝓞 F)) : ℝ) : ℂ) * lam (a.blk i)) := by
    intro lam w
    rw [Multiset.map_map]
    congr 1
    funext i
    rw [Function.comp_apply, mul_pow, ← Complex.exp_nat_mul]
    push_cast
    rw [mul_assoc]
  constructor
  · rintro ⟨lam, h1, h2⟩
    refine ⟨_, _, ⟨lam, fun _ => rfl, fun _ _ => rfl⟩, funext h1, fun w hw => ?_⟩
    rw [h2 w hw, bcSat, key]
  · rintro ⟨Λ', t', ⟨lam, h1, h2⟩, rfl, h3⟩
    refine ⟨lam, fun τ => h1 _, fun w hw => ?_⟩
    rw [h3 w hw, bcSat, h2 _ (fun h => hw ((hS w).2 h)), key]
private theorem ke_ms (L : Ix K n → ℂ) (w : (K →+* ℂ) → Equiv.Perm (Fin n)) :
    msOf (L ∘ Equiv.prodCongrRight w) = msOf L := by
  funext τ
  rw [msOf, msOf]
  conv_rhs => rw [← Multiset.map_univ_val_equiv (w τ), Multiset.map_map]
  rfl
private theorem ke_fam (S : Set (Pl K)) (a : AF K n) :
    ∃ b : Fam (Ix K n) {x : Pl K × Fin n // x.1 ∉ S}, ∀ (L : Ix K n → ℂ) (t : Pl K → Multiset ℂ),
      (a.Pt S (msOf L) t → ∃ σ ∈ blkW K n, b.Mem (L ∘ σ) fun x => hval t x.1) ∧
      ((∀ w ∉ S, (t w).card = n) → ∀ σ ∈ blkW K n, b.Mem (L ∘ σ) (fun x => hval t x.1) → a.Pt S (msOf L) t) := by
  classical
  obtain ⟨τ₀⟩ : Nonempty (K →+* ℂ) := inferInstance
  obtain ⟨sec, hsec⟩ := a.surj.hasRightInverse
  let b : Fam (Ix K n) {x : Pl K × Fin n // x.1 ∉ S} :=
    { r := a.r
      Λ := a.Λ
      emb := Matrix.of fun x l => if a.blk x.2 = l then 1 else 0
      pr := Matrix.of fun l x => if x = (τ₀, sec l) then 1 else 0
      pr_emb := by
        ext l l'
        rw [Matrix.mul_apply, Finset.sum_eq_single (τ₀, sec l)]
        · simp [hsec l, Matrix.one_apply]
        · intro x _ hx
          simp [hx]
        · simp
      h := fun x => (Finset.univ.val.map fun i => (AddMonoidAlgebra.single
        (fun l => if a.blk i = l then a.c x.1.1 else 0) (C (a.β (x.1.1, i))) : EP (Fin a.r))).esymm (x.1.2 + 1) }
  have h1 : ∀ (lam : Fin a.r → ℂ) (x : Ix K n), ∑ j, (b.emb x j : ℂ) * lam j = lam (a.blk x.2) := by
    intro lam x
    simp [b, apply_ite]
  have h2 : ∀ (lam : Fin a.r → ℂ) x, ev lam (b.h x) = (Finset.univ.val.map fun i =>
      a.β (x.1.1, i) * Complex.exp (a.c x.1.1 * lam (a.blk i))).esymm (x.1.2 + 1) := by
    intro lam x
    rw [ke_esymm_map, Multiset.map_map]
    congr 2
    funext i
    simp [ev, PositivityTheory.Rg.Fx.lift, expChar, apply_ite]
  refine ⟨b, fun L t => ⟨?_, ?_⟩⟩
  · rintro ⟨lam, hL, ht⟩
    choose w hw using fun τ => ke_perm _ _ (hL τ)
    refine ⟨_, ⟨w, rfl⟩, lam, fun x => ?_, fun x => ?_⟩
    · rw [h1]
      exact (congrFun (hw x.1) x.2).symm
    · rw [h2, ← ht _ x.2]
      rfl
  · rintro hc _ ⟨w, rfl⟩ ⟨lam, hL, ht⟩
    refine ⟨lam, fun τ => ?_, fun v hv => ?_⟩
    · rw [← ke_ms L w, msOf]
      congr 1
      funext i
      rw [hL, h1]
    · refine ke_ext _ _ (hc v hv) (by simp) fun i => ?_
      exact (ht ⟨(v, i), hv⟩).trans (h2 _ _)
private theorem ke_main (S : Set (Pl K)) (B : Type) [Fintype B] (a : B → AF K n) (L : Ix K n → ℂ)
    (t : Pl K → Multiset ℂ) (hc : ∀ w ∉ S, (t w).card = n) (h : ∀ i, ¬ (a i).Pt S (msOf L) t) :
    ∃ Φ : KF (Ix K n) (Pl K × Fin n), admitted S Φ ∧ evK L (hval t) Φ ≠ 0 ∧
      ∀ i L' t', (a i).Pt S (msOf L') t' → evK L' (hval t') Φ = 0 := by
  classical
  choose b hb using fun i => ke_fam S (a i)
  obtain ⟨G, hG1, hG2, hG3⟩ := killing0 _ _ B (blkW K n) b L (fun x => hval t x.1)
    fun σ hσ i hm => h i ((hb i L t).2 hc σ hσ hm)
  have hr : ∀ (L' : Ix K n → ℂ) (h' : Pl K × Fin n → ℂ),
      evK L' h' (rename Subtype.val G) = evK L' (fun x => h' x.1) G := by
    intro L' h'
    rw [evK, evK, coe_eval₂Hom, coe_eval₂Hom, eval₂_rename]
    rfl
  refine ⟨rename Subtype.val G, ⟨fun w => ?_, fun x hx => ?_⟩, by rwa [hr], fun i L' t' hp => ?_⟩
  · rw [map_rename]
    have h0 := hG1 (Equiv.prodCongrRight w) ⟨w, rfl⟩
    have h1 : (Equiv.prodCongrRight w : Ix K n → Ix K n) = fun x => (x.1, w x.1 x.2) := rfl
    rw [h1] at h0
    rw [h0]
  · obtain ⟨y, -, rfl⟩ := mem_vars_rename _ _ hx
    exact y.2
  · obtain ⟨σ, hσ, hm⟩ := (hb i L' t').1 hp
    rw [hr, ← hG1 σ hσ, ke_evK_ren]
    exact (sub_eq_zero_iff _ _ _ _).1 (hG2 i) _ _ hm
end UpperTheory.ConvolutionTheory.Ci
end
end

set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain MvPolynomial Filter Topology UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.Ci
noncomputable section
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.Ci
open PositivityTheory.Rg.Fx UpperTheory.ConvolutionTheory.FX
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
namespace UpperTheory.ConvolutionTheory.Ci
theorem _root_.solution (hP : ParEx)
    (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsTotallyComplex F] [IsTotallyComplex E]
    (n : ℕ) (SE : Set (Pl E)) (SF : Set (Pl F)) (hS : ∀ w : Pl E, w ∈ SE ↔ w.under (𝓞 F) ∈ SF)
    (B B' : Type) [Fintype B] [Fintype B'] (b : B → Datum E n) (b' : B' → Datum F n)
    (hb : ∀ i, ∃ Λ t, (b i).Pt SE Λ t) (hb' : ∀ i, ∃ Λ t, (b' i).Pt SF Λ t)
    (L : Ix E n → ℂ) (t : Pl E → Multiset ℂ) (hc : ∀ w ∉ SE, (t w).card = n) (h : ∀ i, ¬ (b i).Pt SE (msOf L) t)
    (h' : ∀ i Λ' t', (b' i).Pt SF Λ' t' → ¬ (msOf L = bcInf Λ' ∧ ∀ w ∉ SE, t w = bcSat t' w)) :
    ∃ Φ : KF (Ix E n) (Pl E × Fin n), admitted SE Φ ∧ evK L (hval t) Φ ≠ 0 ∧ (∀ i, Kills SE Φ (b i)) ∧
      ∀ i (L' : Ix F n → ℂ) t', (b' i).Pt SF (msOf L') t' →
        evK (fun y : Ix E n => L' (y.1.comp (algebraMap F E), y.2)) (hval (bcSat t')) Φ = 0 := by
  choose a ha using fun i => ke_datum hP SE (b i) (hb i)
  choose a' ha' using fun i => ke_datum hP SF (b' i) (hb' i)
  choose a'' ha'' using fun i => ke_bc SE SF hS (a' i)
  obtain ⟨Φ, h1, h2, h3⟩ := ke_main SE (B ⊕ B') (Sum.elim a a'') L t hc (by
    rintro (i | i) hp
    · exact h i ((ha i _ _).2 hp)
    · obtain ⟨Λ', t', hp', he⟩ := (ha'' i _ _).1 hp
      exact h' i Λ' t' ((ha' i _ _).2 hp') he)
  refine ⟨Φ, h1, h2, fun i L' t' hp => h3 (Sum.inl i) L' t' ((ha i _ _).1 hp), fun i L' t' hp => ?_⟩
  exact h3 (Sum.inr i) _ _ ((ha'' i _ _).2 ⟨_, t', (ha' i _ _).1 hp, rfl, fun _ _ => rfl⟩)
end UpperTheory.ConvolutionTheory.Ci
