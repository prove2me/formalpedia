-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.C.cuspTrBand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T00:53:18.992117+00:00
-- url     : https://prove2.me/submissions/80d2a682-b96e-4c08-a8ed-6abd6dd54b22

import Definitions.hex_7b.hex_11.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_DecayTraceClassAlt
import Definitions.hex_49.hex_4c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_EigSplit
import Definitions.hex_2c.hex_2e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_EigSummands
import Definitions.hex_3e.hex_f2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_SummandsSpan
import Definitions.hex_b5.hex_48.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_TwistUnitary
import Definitions.hex_b0.hex_3c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_CuspTrBand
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
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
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
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_56.hex_09.Thm_GroundTheory_Automorphic_UnitaryRep_IsInvariant_topologicalClosure
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_72.hex_ec.Thm_GroundTheory_Automorphic_UnitaryRep_directSum_apply
import Theorems.hex_37.hex_7b.Thm_GroundTheory_Automorphic_altSum_zero
import Theorems.hex_ad.hex_41.Thm_GroundTheory_Automorphic_coe_diagConj
import Theorems.hex_a2.hex_dd.Thm_GroundTheory_Automorphic_coe_diagonalGL
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_e5.hex_41.Thm_GroundTheory_Automorphic_diagUnipotentHomeomorph_apply
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_a4.hex_54.Thm_GroundTheory_Automorphic_iwasawaDelta_one
import Theorems.hex_b9.hex_3e.Thm_GroundTheory_Automorphic_traceNorm_comp_right_le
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
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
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
import Theorems.hex_9a.hex_80.Thm_UpperTheory_ConvolutionTheory_C_eigSplit
import Theorems.hex_a6.hex_3d.Thm_UpperTheory_ConvolutionTheory_C_eigSummands
import Theorems.hex_de.hex_7b.Thm_UpperTheory_ConvolutionTheory_C_summandsSpan
import Theorems.hex_90.hex_53.Thm_UpperTheory_ConvolutionTheory_C_twistUnitary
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
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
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
open MeasureTheory NumberField GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum PositivityTheory.Rg.Tf.Core UpperTheory.ConvolutionTheory.C
private theorem summand_map {G H : Type} [Group G] [TopologicalSpace G] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (π : UnitaryRep G H) (W : Submodule ℂ H) (e : G ≃* G)
    (U : H ≃ₗᵢ[ℂ] H) (hU : ∀ g v, U (π g v) = π (e g) (U v)) (hW : W.map (U : H →ₗ[ℂ] H) = W)
    {V : Submodule ℂ H} (hV : IsSummandOf π W V) : IsSummandOf π W (V.map (U : H →ₗ[ℂ] H)) where
  le := by
    rintro _ ⟨v, hv, rfl⟩
    rw [← hW]
    exact ⟨v, hV.le hv, rfl⟩
  closed := by
    rw [Submodule.map_coe]
    exact U.toHomeomorph.isClosedMap _ hV.closed
  inv := by
    rintro g _ ⟨v, hv, rfl⟩
    refine ⟨π (e.symm g) v, hV.inv _ _ hv, ?_⟩
    have := hU (e.symm g) v
    simpa using this
  ne_bot := by
    intro h
    refine hV.ne_bot ((Submodule.eq_bot_iff _).2 fun v hv => ?_)
    have h1 : U v ∈ V.map (U : H →ₗ[ℂ] H) := ⟨v, hv, rfl⟩
    rw [h] at h1
    simpa using h1
  irred := by
    intro V' hle hcl hinv
    have hle' : V'.comap (U : H →ₗ[ℂ] H) ≤ V := by
      intro v hv
      obtain ⟨w, hw, hwv⟩ := hle hv
      have : w = v := U.injective hwv
      exact this ▸ hw
    have hcl' : IsClosed (V'.comap (U : H →ₗ[ℂ] H) : Set H) := hcl.preimage U.continuous
    have hinv' : π.IsInvariant (V'.comap (U : H →ₗ[ℂ] H)) := by
      intro g v hv
      change U (π g v) ∈ V'
      rw [hU]
      exact hinv _ _ hv
    rcases hV.irred _ hle' hcl' hinv' with h | h
    · left
      refine (Submodule.eq_bot_iff _).2 fun y hy => ?_
      have h1 : U.symm y ∈ V'.comap (U : H →ₗ[ℂ] H) := by
        change U (U.symm y) ∈ V'
        simpa using hy
      rw [h] at h1
      simpa using h1
    · right
      refine le_antisymm hle ?_
      rintro _ ⟨v, hv, rfl⟩
      rw [← h] at hv
      exact hv
private theorem preserves_closure {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (V : ι → Submodule ℂ H) (W : Submodule ℂ H) (hc : IsClosed (W : Set H))
    (hspan : (⨆ i, V i).topologicalClosure = W) (B : H →L[ℂ] H) (hB : ∀ i, ∀ v ∈ V i, B v ∈ V i)
    (hle : ∀ i, V i ≤ W) : ∀ v ∈ W, B v ∈ W := by
  have hcl : IsClosed ((W.comap (B : H →ₗ[ℂ] H) : Submodule ℂ H) : Set H) := hc.preimage B.continuous
  have h1 : (⨆ i, V i) ≤ W.comap (B : H →ₗ[ℂ] H) := iSup_le fun i v hv => hle i (hB i v hv)
  have h2 := Submodule.topologicalClosure_minimal _ h1 hcl
  rw [hspan] at h2
  exact fun v hv => h2 hv
private theorem trOn_eig_zero {G H : Type} [Group G] [TopologicalSpace G] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (π : UnitaryRep G H) (W : Submodule ℂ H) (e : G ≃* G)
    (U : H ≃ₗᵢ[ℂ] H) (hU : ∀ g v, U (π g v) = π (e g) (U v)) (hW : W.map (U : H →ₗ[ℂ] H) = W)
    (hmult : ∀ V V', IsSummandOf π W V → IsSummandOf π W V' → V ≠ V' → V ⟂ V')
    (T : H →L[ℂ] H) (hT : ∀ V, IsSummandOf π W V → ∀ v ∈ V, T v ∈ V) (A : H →L[ℂ] H) (x : ℝ)
    {V : Submodule ℂ H} (hV : IsSummandOf π W V) (hne : V.map (U : H →ₗ[ℂ] H) ≠ V) :
    trOn (eigIn V A x) (T ∘L (U : H →L[ℂ] H)) = 0 := by
  have hm := summand_map π W e U hU hW hV
  have ho : V.map (U : H →ₗ[ℂ] H) ⟂ V := hmult _ _ hm hV hne
  have hEV : eigIn V A x ≤ V := inf_le_left
  have hcE : (eigIn V A x).topologicalClosure ≤ V :=
    Submodule.topologicalClosure_minimal _ hEV hV.closed
  have h0 : prj (eigIn V A x) ∘L (T ∘L (U : H →L[ℂ] H)) ∘L prj (eigIn V A x) = 0 := by
    ext y
    have hy : prj (eigIn V A x) y ∈ V := hcE (Submodule.starProjection_apply_mem _ _)
    have hz : T (U (prj (eigIn V A x) y)) ∈ V.map (U : H →ₗ[ℂ] H) := hT _ hm _ ⟨_, hy, rfl⟩
    have hz' : T (U (prj (eigIn V A x) y)) ∈ (eigIn V A x).topologicalClosureᗮ := by
      rw [Submodule.orthogonal_closure]
      exact Submodule.orthogonal_le hEV (ho hz)
    exact (Submodule.starProjection_apply_eq_zero_iff _).2 hz'
  unfold trOn
  rw [h0]
  simp [trace]
private theorem band_core {G H : Type} [Group G] [TopologicalSpace G] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (π : UnitaryRep G H) (W : Submodule ℂ H) (e : G ≃* G)
    (U : H ≃ₗᵢ[ℂ] H) (hU : ∀ g v, U (π g v) = π (e g) (U v)) (hW : W.map (U : H →ₗ[ℂ] H) = W)
    (hspan : (⨆ V : {V // IsSummandOf π W V}, V.1).topologicalClosure = W)
    (hmult : ∀ V V', IsSummandOf π W V → IsSummandOf π W V' → V ≠ V' → V ⟂ V')
    (A : H →L[ℂ] H) (hA0 : 0 ≤ A) (hAV : ∀ V, IsSummandOf π W V → ∀ v ∈ V, A v ∈ V)
    (hAc : IsCompactOperator (A ∘L prj W)) (η : ℝ) (hη : 0 < η) :
    ∃ S : Finset (ℝ × Submodule ℂ H),
      (∀ p, p ∈ S ↔ η < p.1 ∧ IsSummandOf π W p.2 ∧ p.2.map (U : H →ₗ[ℂ] H) = p.2 ∧
        eigIn p.2 A p.1 ≠ ⊥) ∧
      (∀ p ∈ S, FiniteDimensional ℂ (eigIn p.2 A p.1)) ∧
      ∀ (φ : ℝ → ℝ) (c : ℝ) (T : H →L[ℂ] H), Continuous φ → 0 ≤ c →
        (∀ x ∈ Set.Icc 0 η, |φ x| ≤ c) →
        (∀ V, IsSummandOf π W V → ∀ v ∈ V, T v ∈ V) → IsTraceClass (prj W ∘L T ∘L prj W) →
        ‖trace (prj W ∘L cfc φ A ∘L T ∘L (U : H →L[ℂ] H) ∘L prj W) -
            ∑ p ∈ S, (φ p.1 : ℂ) * trOn (eigIn p.2 A p.1) (T ∘L (U : H →L[ℂ] H))‖ ≤
          c * (traceNorm (prj W ∘L T ∘L prj W)).toReal := by
  classical
  have hc : IsClosed (W : Set H) := by
    rw [← hspan]
    exact Submodule.isClosed_topologicalClosure _
  have hWcl : W.topologicalClosure = W := hc.submodule_topologicalClosure_eq
  have hPmem : ∀ y, prj W y ∈ W := fun y => by
    have : prj W y ∈ W.topologicalClosure := Submodule.starProjection_apply_mem _ _
    rwa [hWcl] at this
  have hPself : ∀ y ∈ W, prj W y = y := fun y hy =>
    Submodule.starProjection_eq_self_iff.2 (by rw [hWcl]; exact hy)
  have hUW : ∀ v ∈ W, U v ∈ W := fun w hw => by
    rw [← hW]
    exact ⟨w, hw, rfl⟩
  have hle : ∀ i : {V // IsSummandOf π W V}, i.1 ≤ W := fun i => i.2.le
  have hpres : ∀ B : H →L[ℂ] H, (∀ V, IsSummandOf π W V → ∀ v ∈ V, B v ∈ V) → ∀ v ∈ W, B v ∈ W :=
    fun B hB => preserves_closure (fun i : {V // IsSummandOf π W V} => i.1) W hc hspan B
      (fun i => hB i.1 i.2) hle
  have hAW := hpres A hAV
  obtain ⟨S0, hS1, hS2, hS3⟩ := UpperTheory.ConvolutionTheory.C.eigSplit H W A hc hA0 hAW hAc η hη
  have hsa : IsSelfAdjoint A := hA0.isSelfAdjoint
  have hex : ∀ x ∈ S0, ∃ s : Finset {V // IsSummandOf π W V},
      (∀ i, i ∈ s ↔ eigIn i.1 A x ≠ ⊥) ∧ ∀ B : H →L[ℂ] H,
        trOn (eigIn W A x) B = ∑ i ∈ s, trOn (eigIn i.1 A x) B := by
    intro x hx
    obtain ⟨s, h1, -, h3⟩ := UpperTheory.ConvolutionTheory.C.eigSummands H {V // IsSummandOf π W V} (fun i => i.1) W A x
      (fun i => i.2.closed)
      (fun a b hab => hmult a.1 b.1 a.2 b.2 fun h => hab (Subtype.ext h)) hspan hsa
      (fun i => hAV i.1 i.2) (hS2 x hx)
    exact ⟨s, h1, h3⟩
  choose! s hs1 hs2 using hex
  have hEle : ∀ {V : Submodule ℂ H} (x : ℝ), V ≤ W → eigIn V A x ≤ eigIn W A x :=
    fun {V} x h => inf_le_inf_right _ h
  let f : ℝ → Finset (ℝ × Submodule ℂ H) := fun x =>
    ((s x).filter fun i => i.1.map (U : H →ₗ[ℂ] H) = i.1).image fun i => (x, i.1)
  have hmemS : ∀ p, p ∈ S0.biUnion f ↔ η < p.1 ∧ IsSummandOf π W p.2 ∧
      p.2.map (U : H →ₗ[ℂ] H) = p.2 ∧ eigIn p.2 A p.1 ≠ ⊥ := by
    rintro ⟨x, V⟩
    simp only [Finset.mem_biUnion, f, Finset.mem_image, Finset.mem_filter, Prod.mk.injEq]
    constructor
    · rintro ⟨y, hy, i, ⟨hi, hst⟩, rfl, rfl⟩
      exact ⟨((hS1 y).1 hy).1, i.2, hst, (hs1 y hy i).1 hi⟩
    · rintro ⟨h1, h2, h3, h4⟩
      have hx : x ∈ S0 := (hS1 x).2 ⟨h1, fun hb => h4 (le_bot_iff.1 (hb ▸ hEle x h2.le))⟩
      exact ⟨x, hx, ⟨V, h2⟩, ⟨(hs1 x hx ⟨V, h2⟩).2 h4, h3⟩, rfl, rfl⟩
  refine ⟨S0.biUnion f, hmemS, ?_, ?_⟩
  · intro p hp
    obtain ⟨h1, h2, -, h4⟩ := (hmemS p).1 hp
    have hx : p.1 ∈ S0 := (hS1 _).2 ⟨h1, fun hb => h4 (le_bot_iff.1 (hb ▸ hEle _ h2.le))⟩
    haveI := hS2 _ hx
    exact Submodule.finiteDimensional_of_le (hEle p.1 h2.le)
  · intro φ c T hφ hc0 hb hT htr
    have hTW := hpres T hT
    have hcomp : prj W ∘L (T ∘L (U : H →L[ℂ] H)) ∘L prj W =
        (prj W ∘L T ∘L prj W) ∘L ((U : H →L[ℂ] H) ∘L prj W) := by
      ext y
      change prj W (T (U (prj W y))) = prj W (T (prj W (U (prj W y))))
      rw [hPself _ (hUW _ (hPmem y))]
    have hUP : ‖(U : H →L[ℂ] H) ∘L prj W‖ₑ ≤ 1 := by
      refine enorm_le_one_of_norm_le_one (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_)
      change ‖U (prj W y)‖ ≤ 1 * ‖y‖
      rw [U.norm_map, one_mul]
      exact Submodule.norm_starProjection_apply_le _ _
    have hnorm : traceNorm (prj W ∘L (T ∘L (U : H →L[ℂ] H)) ∘L prj W) ≤
        traceNorm (prj W ∘L T ∘L prj W) := by
      rw [hcomp]
      refine (traceNorm_comp_right_le _ _).trans ?_
      calc _ ≤ 1 * traceNorm (prj W ∘L T ∘L prj W) := by gcongr
        _ = _ := one_mul _
    have htc : IsTraceClass (prj W ∘L (T ∘L (U : H →L[ℂ] H)) ∘L prj W) := hnorm.trans_lt htr
    have hmain := hS3 φ c (T ∘L (U : H →L[ℂ] H)) hφ hc0 hb htc
    have hfirst : trOn W (cfc φ A ∘L prj W ∘L (T ∘L (U : H →L[ℂ] H))) =
        trace (prj W ∘L cfc φ A ∘L T ∘L (U : H →L[ℂ] H) ∘L prj W) := by
      unfold trOn
      congr 1
      ext y
      change prj W (cfc φ A (prj W (T (U (prj W y))))) = prj W (cfc φ A (T (U (prj W y))))
      rw [hPself _ (hTW _ (hUW _ (hPmem y)))]
    have hsum : ∑ p ∈ S0.biUnion f, (φ p.1 : ℂ) * trOn (eigIn p.2 A p.1) (T ∘L (U : H →L[ℂ] H)) =
        ∑ x ∈ S0, (φ x : ℂ) * trOn (eigIn W A x) (T ∘L (U : H →L[ℂ] H)) := by
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun x hx => ?_
        rw [Finset.sum_image, hs2 x hx, Finset.mul_sum, Finset.sum_filter]
        · refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs with hst
          · rfl
          · rw [trOn_eig_zero π W e U hU hW hmult T hT A x i.2 hst, mul_zero]
        · intro a _ b _ hab
          exact Subtype.ext (congrArg Prod.snd hab)
      · intro x _ y _ hxy
        refine Finset.disjoint_left.2 fun p hp hq => hxy ?_
        simp only [f, Finset.mem_image] at hp hq
        obtain ⟨i, -, rfl⟩ := hp
        obtain ⟨j, -, hj⟩ := hq
        exact (congrArg Prod.fst hj).symm
    rw [hsum, ← hfirst]
    refine hmain.trans ?_
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono htr.ne hnorm) hc0
private theorem prj_eq_star {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (W : Submodule ℂ H) [W.HasOrthogonalProjection] (hc : IsClosed (W : Set H)) :
    prj W = W.starProjection := by
  have key : ∀ (K K' : Submodule ℂ H) [K.HasOrthogonalProjection] [K'.HasOrthogonalProjection],
      K = K' → K.starProjection = K'.starProjection := by
    intro K K' _ _ h
    subst h
    rfl
  exact key _ _ hc.submodule_topologicalClosure_eq
end

set_option autoImplicit false
open MeasureTheory NumberField GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum PositivityTheory.Rg.Tf.Core UpperTheory.ConvolutionTheory.C
namespace UpperTheory.ConvolutionTheory.C
theorem _root_.solution :
    UpperTheory.ConvolutionTheory.C.CuspTrBand := by
  intro K _ _ n μ _ θ hm A hA0 hAV hAc η hη
  obtain ⟨U, hU1, hU2, hU3⟩ := UpperTheory.ConvolutionTheory.C.twistUnitary K n μ θ
  have hspan := UpperTheory.ConvolutionTheory.C.summandsSpan K n μ
  have hc : IsClosed (cuspidalL2 μ : Set (L2 μ)) := by
    rw [← hspan]
    exact Submodule.isClosed_topologicalClosure _
  have hP : Pc μ = prj (cuspidalL2 μ) := (prj_eq_star _ hc).symm
  rw [hP] at hAc ⊢
  have := band_core (rightRegularRep (Gam K n) μ) (cuspidalL2 μ) θ.e.toMulEquiv U
    (fun g v => hU2 g v) hU3 hspan (fun V V' h h' hne => hm V V' h h' hne) A hA0 hAV hAc η hη
  rw [← hU1]
  exact this
end UpperTheory.ConvolutionTheory.C
