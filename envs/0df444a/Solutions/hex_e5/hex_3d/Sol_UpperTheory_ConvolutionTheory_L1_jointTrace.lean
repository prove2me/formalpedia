-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.L1.jointTrace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T00:49:28.34092+00:00
-- url     : https://prove2.me/submissions/1cc869c0-d4f9-420e-a789-9b9a01639933

import Mathlib
import Definitions.hex_9c.hex_4a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TrDefs
import Definitions.hex_63.hex_7c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_CutIrr
import Definitions.hex_ce.hex_4d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_AlgTrace
import Definitions.hex_de.hex_19.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_JointTrace
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_7b.hex_b3.Thm_GroundTheory_Automorphic_ArchWhittakerC_KT_coe_compr_apply
import Theorems.hex_77.hex_32.Thm_GroundTheory_Automorphic_ArchWhittakerC_KT_mem_W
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
import Theorems.hex_6b.hex_ba.Thm_GroundTheory_Automorphic_AutomorphicForm_UEnv_induction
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
import Theorems.hex_dc.hex_58.Thm_GroundTheory_Automorphic_HarishChandra_U_induction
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
import Theorems.hex_af.hex_04.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_comp_left
import Theorems.hex_31.hex_1d.Thm_GroundTheory_Automorphic_IsTraceClass_comp_left
import Theorems.hex_7b.hex_d1.Thm_GroundTheory_Automorphic_IsTraceClass_hasSum_trace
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
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_56.hex_09.Thm_GroundTheory_Automorphic_UnitaryRep_IsInvariant_topologicalClosure
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_72.hex_ec.Thm_GroundTheory_Automorphic_UnitaryRep_directSum_apply
import Theorems.hex_20.hex_43.Thm_GroundTheory_Automorphic_UnitaryRep_inner_map_left
import Theorems.hex_37.hex_7b.Thm_GroundTheory_Automorphic_altSum_zero
import Theorems.hex_ad.hex_41.Thm_GroundTheory_Automorphic_coe_diagConj
import Theorems.hex_a2.hex_dd.Thm_GroundTheory_Automorphic_coe_diagonalGL
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_e5.hex_41.Thm_GroundTheory_Automorphic_diagUnipotentHomeomorph_apply
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_9d.hex_29.Thm_GroundTheory_Automorphic_isHilbertSchmidt_iff
import Theorems.hex_7d.hex_c3.Thm_GroundTheory_Automorphic_isTraceClass_comp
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
import Theorems.hex_de.hex_ef.Thm_UpperTheory_ConvolutionTheory_L1_algTrace
import Theorems.hex_1a.hex_d1.Thm_UpperTheory_ConvolutionTheory_L1_cutIrr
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
noncomputable section
open GroundTheory.Automorphic UpperTheory.ConvolutionTheory.C
open scoped InnerProductSpace
namespace UpperTheory.ConvolutionTheory.L1
section Hilbert
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
private lemma prj_orth {M : Submodule ℂ H} (hM : IsClosed (M : Set H)) (x : H) {w : H} (hw : w ∈ M) :
    ⟪x - prj M x, w⟫_ℂ = 0 := by
  exact (Submodule.mem_orthogonal' _ _).1
    (Submodule.sub_starProjection_mem_orthogonal (K := M.topologicalClosure) x) w
    (M.le_topologicalClosure hw)
private lemma prj_eq {M : Submodule ℂ H} (hM : IsClosed (M : Set H)) {u v : H} (hv : v ∈ M)
    (ho : ∀ w ∈ M, ⟪u - v, w⟫_ℂ = 0) : prj M u = v := by
  have h : M.topologicalClosure = M := hM.submodule_topologicalClosure_eq
  exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := M.topologicalClosure)
    (M.le_topologicalClosure hv) fun w hw => ho w (by rwa [h] at hw)
private lemma prj_of_mem {M : Submodule ℂ H} (hM : IsClosed (M : Set H)) {v : H} (hv : v ∈ M) :
    prj M v = v :=
  prj_eq hM hv fun w _ => by simp
private lemma inner_prj_left {M : Submodule ℂ H} (hM : IsClosed (M : Set H)) (x : H) {w : H}
    (hw : w ∈ M) : ⟪prj M x, w⟫_ℂ = ⟪x, w⟫_ℂ := by
  have := prj_orth hM x hw
  rw [inner_sub_left, sub_eq_zero] at this
  exact this.symm
private lemma prj_congr {M : Submodule ℂ H} (hM : IsClosed (M : Set H)) {a b : H}
    (h : ∀ w ∈ M, ⟪a, w⟫_ℂ = ⟪b, w⟫_ℂ) : prj M a = prj M b := by
  refine prj_eq hM (prj_mem hM b) fun w hw => ?_
  rw [inner_sub_left, h w hw, ← inner_sub_left]
  exact prj_orth hM b hw
private lemma inner_prj_symm {M : Submodule ℂ H} (hM : IsClosed (M : Set H)) (x y : H) :
    ⟪prj M x, y⟫_ℂ = ⟪x, prj M y⟫_ℂ := by
  have h1 : ⟪prj M x, y⟫_ℂ = ⟪prj M x, prj M y⟫_ℂ := by
    rw [← inner_conj_symm, ← inner_prj_left hM y (prj_mem hM x), inner_conj_symm]
  rw [h1, inner_prj_left hM x (prj_mem hM y)]
private lemma comm_prj {M : Submodule ℂ H} (hM : IsClosed (M : Set H)) (B B' : H →L[ℂ] H)
    (hadj : ∀ x y, ⟪B x, y⟫_ℂ = ⟪x, B' y⟫_ℂ) (h1 : ∀ v ∈ M, B v ∈ M) (h2 : ∀ v ∈ M, B' v ∈ M)
    (x : H) : prj M (B x) = B (prj M x) := by
  refine prj_eq hM (h1 _ (prj_mem hM x)) fun w hw => ?_
  rw [← map_sub, hadj]
  exact prj_orth hM x (h2 w hw)
private lemma coe_cmp (W : Submodule ℂ H) [FiniteDimensional ℂ W] (B : H →L[ℂ] H) (w : W) :
    ((cmp W B w : W) : H) = prj W (B w) := rfl
private lemma trOn_eq (W : Submodule ℂ H) [FiniteDimensional ℂ W] (B : H →L[ℂ] H) :
    trOn W B = LinearMap.trace ℂ W (cmp W B) := by
  classical
  have hcl := Submodule.closed_of_finiteDimensional W
  let e := stdOrthonormalBasis ℂ W
  rw [LinearMap.trace_eq_sum_inner _ e]
  have he : Orthonormal ℂ (fun k => ((e k : W) : H)) :=
    e.orthonormal.comp_linearIsometry W.subtypeₗᵢ
  obtain ⟨s, b, hvs, hb⟩ := (he.toSubtypeRange).exists_hilbertBasis_extension
  have hbi : ∀ i, b i = (i : H) := fun i => congrFun hb i
  let f : Fin _ → s := fun k => ⟨(e k : H), hvs (Set.mem_range_self k)⟩
  have hf : Function.Injective f := fun k l h => by
    have : ((e k : W) : H) = (e l : W) := congrArg (fun z : s => (z : H)) h
    exact he.linearIndependent.injective this
  have hbf : ∀ k, b (f k) = (e k : H) := fun k => hbi _

  have hout : ∀ i, i ∉ Set.range f → prj W (b i) = 0 := fun i hi => by
    refine prj_eq hcl W.zero_mem fun w hw => ?_
    have hw' : (w : H) = ∑ k, ⟪(e k : H), w⟫_ℂ • (e k : H) := by
      have := e.sum_repr' (⟨w, hw⟩ : W)
      have h2 := congrArg (Subtype.val) this
      simpa [Submodule.coe_sum] using h2.symm
    rw [sub_zero, hw', inner_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [inner_smul_right, ← hbf k]
    have : ⟪b i, b (f k)⟫_ℂ = 0 := b.orthonormal.2 fun h => hi ⟨k, h.symm⟩
    rw [this, mul_zero]
  have hHS : IsHilbertSchmidt (prj W) := by
    rw [isHilbertSchmidt_iff b]
    have hs : Function.support (fun i => ‖prj W (b i)‖ₑ ^ 2) ⊆ Set.range f := fun i hi => by
      by_contra h
      exact hi (by simp [hout i h])
    rw [← hf.tsum_eq hs, tsum_fintype]
    exact ENNReal.sum_lt_top.2 fun k _ => by
      exact ENNReal.pow_lt_top enorm_lt_top
  have hT : IsTraceClass (prj W ∘L B ∘L prj W) := isTraceClass_comp hHS (hHS.comp_left B)
  have h1 := hT.hasSum_trace b
  have h2 : HasSum ((fun i => ⟪b i, (prj W ∘L B ∘L prj W) (b i)⟫_ℂ) ∘ f) (trace (prj W ∘L B ∘L prj W)) :=
    (hf.hasSum_iff fun i hi => by simp [hout i hi]).2 h1
  unfold trOn
  rw [h2.unique (hasSum_fintype _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Function.comp, hbf, ContinuousLinearMap.comp_apply]
  rw [prj_of_mem hcl (e k).2, Submodule.coe_inner, coe_cmp]
end Hilbert
section Slots
variable {Γ G H : Type} [Group Γ] [TopologicalSpace Γ] [Group G] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {π : UnitaryRep Γ H} {V : Submodule ℂ H} {m : ℕ}
  {ι : Fin (m + 1) → G →* Γ} {E : H →L[ℂ] H} {A : Fin (m + 1) → H →L[ℂ] H} {U : H ≃ₗᵢ[ℂ] H}
private lemma mem_eF {B : H →L[ℂ] H} {y : ℝ} {x : H} : x ∈ eF B y ↔ B x = (y : ℂ) • x :=
  Module.End.mem_eigenspace_iff
private lemma eF_closed (B : H →L[ℂ] H) (y : ℝ) : IsClosed (eF B y : Set H) := by
  have : (eF B y : Set H) = (fun x => B x - (y : ℂ) • x) ⁻¹' {0} := by
    ext x
    simp [mem_eF, sub_eq_zero]
  rw [this]
  exact isClosed_singleton.preimage (by fun_prop)
private lemma mem_R {x : H} : x ∈ eigIn V E 1 ↔ x ∈ V ∧ E x = x := by
  unfold eigIn
  rw [Submodule.mem_inf, Module.End.mem_eigenspace_iff]
  simp
private lemma mem_W {y : ℝ} {x : H} :
    x ∈ jointEig V E A y ↔ x ∈ eigIn V E 1 ∧ ∀ i, x ∈ eF (A i) y := by
  have hh : ∀ i, x ∈ eigIn (eigIn V E 1) (A i) y ↔ x ∈ eigIn V E 1 ∧ x ∈ eF (A i) y :=
    fun i => Submodule.mem_inf
  simp only [jointEig, Submodule.mem_iInf, hh]
  exact ⟨fun h => ⟨(h 0).1, fun i => (h i).2⟩, fun h i => ⟨h.1, h.2 i⟩⟩
private lemma A_sym (h : Slots π V m ι E A U) (i : Fin (m + 1)) (x z : H) :
    ⟪A i x, z⟫_ℂ = ⟪x, A i z⟫_ℂ :=
  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (isSelfAdjoint_of_nonneg (h.A_pos i))) x z
private lemma E_sym (h : Slots π V m ι E A U) (x z : H) : ⟪E x, z⟫_ℂ = ⟪x, E z⟫_ℂ :=
  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 h.E_sa) x z
private lemma Q_mem (h : Slots π V m ι E A U) {y : ℝ} {j : Fin (m + 1)} {x : H}
    (hx : Near V E A y j x) : prj (eF (A j) y) x ∈ jointEig V E A y := by
  have hF := eF_closed (A j) y
  have hV : IsClosed (V : Set H) := h.summand.closed
  obtain ⟨hxR, hxk⟩ := hx
  obtain ⟨hxV, hxE⟩ := mem_R.1 hxR
  have hAF : ∀ k, ∀ v ∈ eF (A j) y, A k v ∈ eF (A j) y := fun k v hv => by
    rw [mem_eF] at hv ⊢
    rw [h.A_A j k, hv, map_smul]
  have hEF : ∀ v ∈ eF (A j) y, E v ∈ eF (A j) y := fun v hv => by
    rw [mem_eF] at hv ⊢
    rw [h.A_E, hv, map_smul]
  have hPV : ∀ v, prj V (A j v) = A j (prj V v) :=
    comm_prj hV (A j) (A j) (A_sym h j) (h.A_mem j) (h.A_mem j)
  have hPVF : ∀ v ∈ eF (A j) y, prj V v ∈ eF (A j) y := fun v hv => by
    rw [mem_eF] at hv ⊢
    rw [← hPV, hv, map_smul]
  have hQV := comm_prj hF (prj V) (prj V) (inner_prj_symm hV) hPVF hPVF x
  refine mem_W.2 ⟨mem_R.2 ⟨?_, ?_⟩, fun k => ?_⟩
  · rw [prj_of_mem hV hxV] at hQV
    rw [hQV]
    exact prj_mem hV _
  · rw [← comm_prj hF E E (E_sym h) hEF hEF x, hxE]
  · by_cases hk : k = j
    · subst hk
      exact prj_mem hF x
    · rw [mem_eF, ← comm_prj hF (A k) (A k) (A_sym h k) (hAF k) (hAF k) x,
        mem_eF.1 (hxk k hk), map_smul]
private lemma inner_P (h : Slots π V m ι E A U) {y : ℝ}
    (hW : IsClosed (jointEig V E A y : Set H)) {j : Fin (m + 1)} {x f : H}
    (hx : Near V E A y j x) (hf : f ∈ eF (A j) y) :
    ⟪prj (jointEig V E A y) x, f⟫_ℂ = ⟪x, f⟫_ℂ := by
  have hP : prj (jointEig V E A y) x = prj (eF (A j) y) x :=
    prj_eq hW (Q_mem h hx) fun w hw => prj_orth (eF_closed _ _) x ((mem_W.1 hw).2 j)
  rw [hP]
  exact inner_prj_left (eF_closed _ _) x hf
private lemma near_of_mem {y : ℝ} {w : H} (hw : w ∈ jointEig V E A y) (j : Fin (m + 1)) :
    Near V E A y j w :=
  ⟨(mem_W.1 hw).1, fun k _ => (mem_W.1 hw).2 k⟩
private lemma pi_eF (h : Slots π V m ι E A U) {y : ℝ} {k j : Fin (m + 1)} (hk : k ≠ j) (g : G)
    {x : H} (hx : x ∈ eF (A k) y) : π (ι j g) x ∈ eF (A k) y := by
  rw [mem_eF] at hx ⊢
  rw [h.A_ι k j hk, hx, map_smul]
private lemma pi_near (h : Slots π V m ι E A U) {y : ℝ} {j : Fin (m + 1)} (g : G) {x : H}
    (hx : Near V E A y j x) : Near V E A y j (π (ι j g) x) :=
  ⟨(cutIrr Γ G H π V m ι E A U h).2.1 j g x hx.1, fun k hk => pi_eF h hk g (hx.2 k hk)⟩
private lemma key (h : Slots π V m ι E A U) {y : ℝ}
    (hW : IsClosed (jointEig V E A y : Set H)) {i : Fin (m + 1)} (g : G) {u : H}
    (hu : u ∈ eF (A i) y) :
    prj (jointEig V E A y) (π (ι i g) (prj (jointEig V E A y) u)) =
      prj (jointEig V E A y) (π (ι i g) u) := by
  refine prj_congr hW fun w hw => ?_
  rw [UnitaryRep.inner_map_left, UnitaryRep.inner_map_left, ← map_inv (ι i)]
  have hx : Near V E A y i (π (ι i g⁻¹) w) := pi_near h _ (near_of_mem hw i)
  rw [inner_prj_symm hW, ← inner_conj_symm, inner_P h hW hx hu, inner_conj_symm]
private lemma key2 (h : Slots π V m ι E A U) {y : ℝ}
    (hW : IsClosed (jointEig V E A y : Set H)) {j : Fin (m + 1)} {x : H}
    (hx : Near V E A y j x) (S : H →L[ℂ] H) (hS : ∀ v, S (A j v) = A j (S v)) :
    prj (jointEig V E A y) (S (prj (jointEig V E A y) x)) = prj (jointEig V E A y) (S x) := by
  refine prj_congr hW fun w hw => ?_
  rw [← ContinuousLinearMap.adjoint_inner_right S, ← ContinuousLinearMap.adjoint_inner_right S]
  refine inner_P h hW hx ?_
  rw [mem_eF]
  refine ext_inner_left ℂ fun z => ?_
  rw [← A_sym h j, ContinuousLinearMap.adjoint_inner_right, hS, A_sym h j,
    mem_eF.1 ((mem_W.1 hw).2 j), inner_smul_right, inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right]
private lemma irr (h : Slots π V m ι E A U) (y : ℝ) [FiniteDimensional ℂ (jointEig V E A y)]
    (p : Submodule ℂ (jointEig V E A y))
    (hp : ∀ i g, ∀ w ∈ p, cmp (jointEig V E A y) (π (ι i g)) w ∈ p) : p = ⊥ ∨ p = ⊤ := by
  have hW : IsClosed (jointEig V E A y : Set H) := Submodule.closed_of_finiteDimensional _
  obtain ⟨hRc, hRinv, hirr⟩ := cutIrr Γ G H π V m ι E A U h
  let p' : Submodule ℂ H := p.map (jointEig V E A y).subtype
  have hp'W : ∀ w ∈ p', w ∈ jointEig V E A y := by
    rintro _ ⟨w, -, rfl⟩
    exact w.2
  have hp'c : IsClosed (p' : Set H) := Submodule.closed_of_finiteDimensional p'
  have hp' : ∀ i g, ∀ w ∈ p', prj (jointEig V E A y) (π (ι i g) w) ∈ p' := by
    rintro i g _ ⟨w, hw, rfl⟩
    exact ⟨_, hp i g w hw, rfl⟩
  let Φ : (Fin (m + 1) → G) →* Γ :=
    MonoidHom.noncommPiCoprod ι (fun i j hij x z => h.ι_comm i j hij x z)
  have hΦ : ∀ i g, Φ (Pi.mulSingle i g) = ι i g := fun i g =>
    MonoidHom.noncommPiCoprod_mulSingle ι i g
  have step : ∀ (g : Fin (m + 1) → G) (s : Finset (Fin (m + 1))), ∀ w ∈ p',
      π (Φ (s.piecewise g 1)) w ∈ eigIn V E 1 ∧
        (∀ k, k ∉ s → π (Φ (s.piecewise g 1)) w ∈ eF (A k) y) ∧
        prj (jointEig V E A y) (π (Φ (s.piecewise g 1)) w) ∈ p' := by
    intro g s
    induction s using Finset.induction_on with
    | empty =>
      intro w hw
      have hw' := hp'W w hw
      simp only [Finset.piecewise_empty, map_one, UnitaryRep.map_one_apply]
      exact ⟨(mem_W.1 hw').1, fun k _ => (mem_W.1 hw').2 k, by rwa [prj_of_mem hW hw']⟩
    | insert a s ha ih =>
      intro w hw
      have e1 : (insert a s).piecewise g 1 = Pi.mulSingle a (g a) * s.piecewise g 1 := by
        ext k
        by_cases hk : k = a
        · subst hk
          simp [ha]
        · simp [hk, Finset.piecewise, Pi.mulSingle_eq_of_ne hk]
      obtain ⟨h1, h2, h3⟩ := ih w hw
      rw [e1, map_mul, hΦ, UnitaryRep.map_mul_apply]
      refine ⟨hRinv a _ _ h1, fun k hk => ?_, ?_⟩
      · rw [Finset.mem_insert, not_or] at hk
        exact pi_eF h hk.1 _ (h2 k hk.2)
      · rw [← key h hW (g a) (h2 a ha)]
        exact hp' a (g a) _ h3
  have hall : ∀ g, ∀ w ∈ p', π (Φ g) w ∈ eigIn V E 1 ∧
      prj (jointEig V E A y) (π (Φ g) w) ∈ p' := fun g w hw => by
    have := step g Finset.univ w hw
    rw [Finset.piecewise_univ] at this
    exact ⟨this.1, this.2.2⟩
  let M : Submodule ℂ H := Submodule.span ℂ {x | ∃ g, ∃ w ∈ p', x = π (Φ g) w}
  have hMR : M ≤ eigIn V E 1 := Submodule.span_le.2 (by
    rintro _ ⟨g, w, hw, rfl⟩
    exact (hall g w hw).1)
  have hCR : M.topologicalClosure ≤ eigIn V E 1 :=
    Submodule.topologicalClosure_minimal _ hMR hRc
  have hCinv : ∀ i g, ∀ v ∈ M.topologicalClosure, π (ι i g) v ∈ M.topologicalClosure := by
    intro i g
    have h1 : M ≤ M.topologicalClosure.comap ((π (ι i g) : H →L[ℂ] H) : H →ₗ[ℂ] H) :=
      Submodule.span_le.2 (by
        rintro _ ⟨g', w, hw, rfl⟩
        refine M.le_topologicalClosure (Submodule.subset_span ⟨Pi.mulSingle i g * g', w, hw, ?_⟩)
        rw [map_mul, hΦ, UnitaryRep.map_mul_apply]
        rfl)
    have hcl : IsClosed
        ((M.topologicalClosure.comap ((π (ι i g) : H →L[ℂ] H) : H →ₗ[ℂ] H) : Submodule ℂ H) :
          Set H) :=
      M.isClosed_topologicalClosure.preimage (π (ι i g)).continuous
    exact fun v hv => Submodule.topologicalClosure_minimal _ h1 hcl hv
  have hCp : ∀ v ∈ M.topologicalClosure, prj (jointEig V E A y) v ∈ p' := by
    have h1 : M ≤ p'.comap ((prj (jointEig V E A y) : H →L[ℂ] H) : H →ₗ[ℂ] H) :=
      Submodule.span_le.2 (by
        rintro _ ⟨g, w, hw, rfl⟩
        exact (hall g w hw).2)
    have hcl : IsClosed
        ((p'.comap ((prj (jointEig V E A y) : H →L[ℂ] H) : H →ₗ[ℂ] H) : Submodule ℂ H) : Set H) :=
      hp'c.preimage (prj (jointEig V E A y)).continuous
    exact fun v hv => Submodule.topologicalClosure_minimal _ h1 hcl hv
  rcases hirr _ hCR M.isClosed_topologicalClosure hCinv with h0 | h1
  · left
    refine (Submodule.eq_bot_iff p).2 fun w hw => ?_
    have hwM : (w : H) ∈ M.topologicalClosure := M.le_topologicalClosure
      (Submodule.subset_span ⟨1, w, ⟨w, hw, rfl⟩, by simp⟩)
    rw [h0] at hwM
    exact Subtype.ext ((Submodule.mem_bot ℂ).1 hwM)
  · right
    refine (Submodule.eq_top_iff').2 fun w => ?_
    have hwC : (w : H) ∈ M.topologicalClosure := by
      rw [h1]
      exact (mem_W.1 w.2).1
    have := hCp _ hwC
    rw [prj_of_mem hW w.2] at this
    obtain ⟨z, hz, hzw⟩ := this
    have : z = w := Subtype.ext hzw
    rwa [← this]
private lemma aux (h : Slots π V m ι E A U) (y : ℝ) [FiniteDimensional ℂ (jointEig V E A y)] :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ (i₀ : Fin (m + 1)) (S : H →L[ℂ] H),
      (∀ j, j ≠ i₀ → ∀ v, S (A j v) = A j (S v)) →
      (∀ j, j ≠ i₀ → ∀ g v, S (π (ι j g) v) = π (ι j g) (S v)) →
      trOn (jointEig V E A y) (S ∘L (U : H →L[ℂ] H)) = c * trOn (jointEig V E A y) S := by
  have hW : IsClosed (jointEig V E A y : Set H) := Submodule.closed_of_finiteDimensional _
  let T : Fin (m + 1) → G → Module.End ℂ (jointEig V E A y) :=
    fun i g => cmp (jointEig V E A y) (π (ι i g))
  have hTc : ∀ i j, i ≠ j → ∀ x z, Commute (T i x) (T j z) := by
    intro i j hij x z
    refine LinearMap.ext fun w => Subtype.ext ?_
    change prj _ (π (ι i x) (prj _ (π (ι j z) w))) = prj _ (π (ι j z) (prj _ (π (ι i x) w)))
    have hwi := (mem_W.1 w.2).2 i
    have hwj := (mem_W.1 w.2).2 j
    rw [key h hW x (pi_eF h hij z hwi), key h hW z (pi_eF h hij.symm x hwj),
      ← UnitaryRep.map_mul_apply, ← UnitaryRep.map_mul_apply, (h.ι_comm i j hij x z).eq]
  have hUW : ∀ w ∈ jointEig V E A y, U w ∈ jointEig V E A y := fun w hw => by
    obtain ⟨hR, hA⟩ := mem_W.1 hw
    obtain ⟨hV, hE⟩ := mem_R.1 hR
    refine mem_W.2 ⟨mem_R.2 ⟨?_, ?_⟩, fun i => ?_⟩
    · rw [← h.U_mem]
      exact ⟨w, hV, rfl⟩
    · rw [← h.U_E, hE]
    · rw [mem_eF, ← h.U_A, mem_eF.1 (hA (i + 1)), map_smul]
  let U0 : Module.End ℂ (jointEig V E A y) :=
    LinearMap.restrict ((U.toLinearEquiv : H ≃ₗ[ℂ] H) : H →ₗ[ℂ] H) hUW
  have hU0 : Function.Injective U0 := fun a b hab =>
    Subtype.ext (U.injective (congrArg Subtype.val hab))
  let UW : (jointEig V E A y) ≃ₗ[ℂ] (jointEig V E A y) := LinearEquiv.ofInjectiveEndo U0 hU0
  have hUWc : ∀ w, ((UW w : jointEig V E A y) : H) = U w := fun w => rfl
  have hUs : ∀ w ∈ jointEig V E A y, U.symm w ∈ jointEig V E A y := fun w hw => by
    have h1 := hUWc (UW.symm ⟨w, hw⟩)
    rw [UW.apply_symm_apply] at h1
    have h2 : w = U (UW.symm ⟨w, hw⟩ : jointEig V E A y) := h1
    rw [h2, U.symm_apply_apply]
    exact Subtype.coe_prop _
  have hUP : ∀ x, prj (jointEig V E A y) (U x) = U (prj (jointEig V E A y) x) :=
    comm_prj hW (U : H →L[ℂ] H) ((U.symm : H ≃ₗᵢ[ℂ] H) : H →L[ℂ] H)
      (fun x z => U.inner_map_eq_flip x z) hUW hUs
  have hint : ∀ i x w, UW (T (i + 1) x w) = T i x (UW w) := by
    intro i x w
    refine Subtype.ext ?_
    change U (prj _ (π (ι (i + 1) x) w)) = prj _ (π (ι i x) (U w))
    rw [← hUP, h.U_ι]
  obtain ⟨c, hc, hcS⟩ := algTrace (jointEig V E A y) G m T hTc (fun p hp => irr h y p hp) UW hint
  refine ⟨c, hc, fun i₀ S hSA hSπ => ?_⟩
  have hcomm : ∀ j, j ≠ i₀ → ∀ x, Commute (cmp (jointEig V E A y) S) (T j x) := by
    intro j hj x
    refine LinearMap.ext fun w => Subtype.ext ?_
    change prj _ (S (prj _ (π (ι j x) w))) = prj _ (π (ι j x) (prj _ (S w)))
    have hSw : S w ∈ eF (A j) y := by
      rw [mem_eF, ← hSA j hj, mem_eF.1 ((mem_W.1 w.2).2 j), map_smul]
    rw [key2 h hW (pi_near h x (near_of_mem w.2 j)) S (hSA j hj), key h hW x hSw, hSπ j hj]
  rw [trOn_eq, trOn_eq, ← hcS i₀ _ hcomm]
  rfl
end Slots
end UpperTheory.ConvolutionTheory.L1
end
end

set_option autoImplicit false
noncomputable section
open GroundTheory.Automorphic UpperTheory.ConvolutionTheory.C
open scoped InnerProductSpace
namespace UpperTheory.ConvolutionTheory.L1
theorem _root_.solution :
    UpperTheory.ConvolutionTheory.L1.JointTrace := by
  intro Γ G H _ _ _ _ _ _ π V m ι E A U h y hfd
  exact aux h y
end UpperTheory.ConvolutionTheory.L1
