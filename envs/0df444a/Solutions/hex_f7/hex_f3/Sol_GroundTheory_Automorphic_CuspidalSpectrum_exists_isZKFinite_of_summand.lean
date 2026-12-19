-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.exists_isZKFinite_of_summand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T01:29:04.474837+00:00
-- url     : https://prove2.me/submissions/91b92ad7-655f-425d-b051-cc80f3892e84

import Mathlib
import Definitions.hex_47.hex_48.Def_GroundTheory_AutomorphicForms_L2LocalComponents_NonEmptyOps
import Definitions.hex_19.hex_d5.Def_GroundTheory_AutomorphicForms_MultiplicityOne_ArchTypeExists
import Definitions.hex_4a.hex_b2.Def_GroundTheory_AutomorphicForms_L2LocalComponents_NonEmpty
import Theorems.hex_1a.hex_d8.Thm_GroundTheory_Automorphic_CuspidalSpectrum_uAction_mem
import Theorems.hex_c8.hex_2f.Thm_GroundTheory_Automorphic_CuspidalSpectrum_starProjection_fixU_mem
import Theorems.hex_99.hex_f7.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archRepT_comm_starProjection
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_6f.hex_db.Thm_GroundTheory_Automorphic_AdelicGLn_isCompact_integralFiniteGL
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
import Theorems.hex_86.hex_7e.Thm_GroundTheory_Automorphic_AutomorphicForm_IsSmoothKZ_uAction
import Theorems.hex_ee.hex_9b.Thm_GroundTheory_Automorphic_AutomorphicForm_archPart_mem_archCompact
import Theorems.hex_3e.hex_b8.Thm_GroundTheory_Automorphic_AutomorphicForm_archQuad_zero
import Theorems.hex_6c.hex_12.Thm_GroundTheory_Automorphic_AutomorphicForm_coe_parGL
import Theorems.hex_10.hex_5e.Thm_GroundTheory_Automorphic_AutomorphicForm_complexCompM_apply
import Theorems.hex_9b.hex_4d.Thm_GroundTheory_Automorphic_AutomorphicForm_complexCompM_archMatOfComps
import Theorems.hex_7f.hex_59.Thm_GroundTheory_Automorphic_AutomorphicForm_complexComp_apply
import Theorems.hex_2a.hex_c1.Thm_GroundTheory_Automorphic_AutomorphicForm_exists_archBump
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra
import Theorems.hex_7e.hex_79.Thm_GroundTheory_Automorphic_AutomorphicForm_matHom_apply
import Theorems.hex_c2.hex_17.Thm_GroundTheory_Automorphic_AutomorphicForm_mat_lieStar
import Theorems.hex_ec.hex_33.Thm_GroundTheory_Automorphic_AutomorphicForm_realCompM_apply
import Theorems.hex_bb.hex_50.Thm_GroundTheory_Automorphic_AutomorphicForm_realCompM_archMatOfComps
import Theorems.hex_37.hex_21.Thm_GroundTheory_Automorphic_AutomorphicForm_realComp_apply
import Theorems.hex_98.hex_e4.Thm_GroundTheory_Automorphic_BanachRep_comp_apply
import Theorems.hex_78.hex_a6.Thm_GroundTheory_Automorphic_BanachRep_continuous_orbit
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_7c.hex_c2.Thm_GroundTheory_Automorphic_CuspidalSpectrum_IsContRep_smul
import Theorems.hex_9b.hex_3c.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archConv_apply
import Theorems.hex_79.hex_65.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archGroupEquiv_apply
import Theorems.hex_10.hex_7c.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archOp_comm
import Theorems.hex_46.hex_0f.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archOp_comm_archCompact
import Theorems.hex_61.hex_87.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archRepT_apply
import Theorems.hex_fd.hex_a6.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archimedeanProjection_apply
import Theorems.hex_bd.hex_74.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archimedeanProjection_maximalCompact
import Theorems.hex_34.hex_bc.Thm_GroundTheory_Automorphic_CuspidalSpectrum_exists_cc_integral_mul_eq
import Theorems.hex_52.hex_d1.Thm_GroundTheory_Automorphic_CuspidalSpectrum_finAvg_apply
import Theorems.hex_3c.hex_f9.Thm_GroundTheory_Automorphic_CuspidalSpectrum_finOne_archP_comm
import Theorems.hex_44.hex_ac.Thm_GroundTheory_Automorphic_CuspidalSpectrum_inner_archOp
import Theorems.hex_1e.hex_13.Thm_GroundTheory_Automorphic_CuspidalSpectrum_integrable_smul_archRepT
import Theorems.hex_99.hex_f9.Thm_GroundTheory_Automorphic_CuspidalSpectrum_integrated_eq_smul_archOp
import Theorems.hex_12.hex_de.Thm_GroundTheory_Automorphic_CuspidalSpectrum_quotFun_mk
import Theorems.hex_b1.hex_85.Thm_GroundTheory_Automorphic_CuspidalSpectrum_starProjection_fixU_comm
import Theorems.hex_1a.hex_7d.Thm_GroundTheory_Automorphic_CuspidalSpectrum_truncInfHom_apply
import Theorems.hex_ab.hex_2f.Thm_GroundTheory_Automorphic_FourierWhittaker_IsUSmooth_continuous
import Theorems.hex_95.hex_1e.Thm_GroundTheory_Automorphic_FourierWhittaker_coe_blockGL
import Theorems.hex_aa.hex_be.Thm_GroundTheory_Automorphic_FourierWhittaker_matEquiv_apply
import Theorems.hex_98.hex_e2.Thm_GroundTheory_Automorphic_GL2Classical_coe_borelGL
import Theorems.hex_0a.hex_57.Thm_GroundTheory_Automorphic_GL2Classical_coe_heckeCusp
import Theorems.hex_8b.hex_d5.Thm_GroundTheory_Automorphic_GL2Classical_coe_heckeModular
import Theorems.hex_20.hex_42.Thm_GroundTheory_Automorphic_GL2Classical_liftEquiv_apply
import Theorems.hex_7c.hex_cf.Thm_GroundTheory_Automorphic_GL2Classical_liftEquiv_symm_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_c7.hex_ab.Thm_GroundTheory_Automorphic_HarishChandra_TopClose_mul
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
import Theorems.hex_f9.hex_a0.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_isSmoothVector_integrated
import Theorems.hex_e6.hex_d9.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_lieEquiv_apply
import Theorems.hex_07.hex_52.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_listOp_nil
import Theorems.hex_50.hex_59.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_uAction_integrated
import Theorems.hex_01.hex_f9.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_uAction_of_commute
import Theorems.hex_af.hex_dc.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_wordSum_nil
import Theorems.hex_af.hex_04.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_comp_left
import Theorems.hex_2a.hex_17.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_smul
import Theorems.hex_27.hex_d2.Thm_GroundTheory_Automorphic_IsStrictUpper_mul_right
import Theorems.hex_31.hex_1d.Thm_GroundTheory_Automorphic_IsTraceClass_comp_left
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_18.hex_56.Thm_GroundTheory_Automorphic_MultiplicityOne_HasContRep_smul
import Theorems.hex_e9.hex_a6.Thm_GroundTheory_Automorphic_MultiplicityOne_coe_finProj
import Theorems.hex_e2.hex_5f.Thm_GroundTheory_Automorphic_MultiplicityOne_coe_levelRep_apply
import Theorems.hex_9d.hex_eb.Thm_GroundTheory_Automorphic_MultiplicityOne_coe_uOne
import Theorems.hex_6f.hex_29.Thm_GroundTheory_Automorphic_MultiplicityOne_exists_fixedSubspace_ne_bot
import Theorems.hex_5f.hex_7c.Thm_GroundTheory_Automorphic_MultiplicityOne_finProj_eq_finOne
import Theorems.hex_94.hex_6c.Thm_GroundTheory_Automorphic_Reduction_HasFiniteContent_smul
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
import Theorems.hex_71.hex_28.Thm_GroundTheory_Automorphic_Reduction_maxCompact_le_normOneGL
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_a1.hex_00.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernelC_apply
import Theorems.hex_e8.hex_2a.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernel_mk
import Theorems.hex_f8.hex_c6.Thm_GroundTheory_Automorphic_RightCosetSpace_rconvCLM_apply
import Theorems.hex_dc.hex_fb.Thm_GroundTheory_Automorphic_RightCosetSpace_rconvQ_mk
import Theorems.hex_da.hex_3b.Thm_GroundTheory_Automorphic_RightCosetSpace_rightRegular_apply
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_d1.hex_49.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_smul
import Theorems.hex_ba.hex_ac.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_sub
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_00.hex_bd.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_smul
import Theorems.hex_5c.hex_13.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_sub
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_5a.hex_e9.Thm_GroundTheory_Automorphic_Sobolev_OpBound_sub
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_72.hex_ec.Thm_GroundTheory_Automorphic_UnitaryRep_directSum_apply
import Theorems.hex_07.hex_c4.Thm_GroundTheory_Automorphic_Whittaker_GoodPiece_smul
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
import Definitions.hex_9e.hex_70.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsLintegralConstantTermL2SqLe
import Definitions.hex_50.hex_76.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspCompact
import Theorems.hex_bd.hex_c9.Thm_GroundTheory_Automorphic_UnitaryRep_comp_integrated_of_mem_intertwiners
import Theorems.hex_22.hex_a8.Thm_GroundTheory_Automorphic_UnitaryRep_subtypeL_mem_intertwiners
import Theorems.hex_9d.hex_c4.Thm_GroundTheory_Automorphic_CuspidalSpectrum_isClosed_cuspidalL2
import Theorems.hex_a6.hex_a2.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_isCompactOperator
import Theorems.hex_4b.hex_35.Thm_GroundTheory_Automorphic_Reduction_isFiniteMeasure_quotientMeasure
import Theorems.hex_46.hex_51.Thm_GroundTheory_Automorphic_RightCosetSpace_integrated_ae_eq_rconvQ
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_47.hex_fa.Thm_GroundTheory_Automorphic_isHilbertSchmidt_of_ae_eq_dual
import Theorems.hex_14.hex_da.Thm_GroundTheory_Global_IdeleClassGroup_mk_surjective
import Definitions.hex_a0.hex_0f.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_DecayUniform
import Definitions.hex_64.hex_93.Def_GroundTheory_AutomorphicForms_DiscreteSpectrumAbstract
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Theorems.hex_47.hex_16.Thm_GroundTheory_Automorphic_UnitaryRep_isCompactOperator_integrated_of_approx
import Theorems.hex_2b.hex_d5.Thm_GroundTheory_Automorphic_CuspidalSpectrum_exists_approx_bound

/- Private copy of GroundTheory.Automorphic.CuspidalSpectrum.subtypeL_comp_integrated with its own proof. -/
section
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => rationalGLOne K n
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.CuspidalSpectrum
private theorem _root_.GroundTheory.Automorphic.CuspidalSpectrum.subtypeL_comp_integrated (f : (normOneGL K n) →₁[μ] ℂ) :
    (cuspidalL2 μ).subtypeL ∘L (cuspRep μ).integrated μ f =
      (rightRegularRep Γ₁ μ).integrated μ f ∘L (cuspidalL2 μ).subtypeL :=
  UnitaryRep.comp_integrated_of_mem_intertwiners (cuspRep μ) μ
    (UnitaryRep.subtypeL_mem_intertwiners _ _ _) f
end GroundTheory.Automorphic.CuspidalSpectrum
end
end

/- Private copy of GroundTheory.Automorphic.CuspidalSpectrum.isCompactOperator_of_forall_norm_rconv_le with its own proof. -/
section
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.rconvQ_mk



set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => rationalGLOne K n
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.CuspidalSpectrum
private theorem _root_.GroundTheory.Automorphic.CuspidalSpectrum.isCompactOperator_of_forall_norm_rconv_le
    (f : CompactlySupportedContinuousMap (normOneGL K n) ℂ) (B : ℝ)
    (hB : ∀ φ ∈ cuspidalL2 μ, ∀ x, ‖rconv Γ₁ μ f φ x‖ ≤ B * ‖φ‖) :
    IsCompactOperator ((cuspRep μ).integrated μ (UnitaryRep.ccToL1 μ f)) := by
  have := isFiniteMeasure_quotientMeasure (K := K) (n := n) μ
  let T := (cuspRep μ).integrated μ (UnitaryRep.ccToL1 μ f)
  let T' : cuspidalL2 μ →L[ℂ] Lp ℂ 2 (quotientMeasure Γ₁ μ) := (cuspidalL2 μ).subtypeL ∘L T
  have hT' : T' = (rightRegularRep Γ₁ μ).integrated μ (UnitaryRep.ccToL1 μ f) ∘L
      (cuspidalL2 μ).subtypeL := subtypeL_comp_integrated μ _
  let e : RightCosetSpace Γ₁ → StrongDual ℂ (cuspidalL2 μ) := fun q =>
    (rconvCLM Γ₁ μ f (Quotient.out q)).comp (cuspidalL2 μ).subtypeL
  have he : ∀ q, ‖e q‖ ≤ max B 0 := by
    intro q
    refine ContinuousLinearMap.opNorm_le_bound _ (le_max_right _ _) fun v => ?_
    change ‖rconv Γ₁ μ f (v : Lp ℂ 2 (quotientMeasure Γ₁ μ)) (Quotient.out q)‖ ≤ _
    refine (hB v v.2 _).trans ?_
    rw [Submodule.coe_norm]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  have hout : ∀ (φ : Lp ℂ 2 (quotientMeasure Γ₁ μ)) (q : RightCosetSpace Γ₁),
      rconvQ Γ₁ μ f φ q = rconv Γ₁ μ f φ (Quotient.out q) := by
    intro φ q
    obtain ⟨a, rfl⟩ := mk_surjective Γ₁ q
    obtain ⟨γ, hγ⟩ := (mk_eq_mk_iff (Γ := Γ₁)).1 (Quotient.out_eq (mk Γ₁ a))
    rw [rconvQ_mk, ← hγ]
    exact (rconv_mul_left Γ₁ μ f φ γ.2 a).symm
  have hae : ∀ v, T' v =ᵐ[quotientMeasure Γ₁ μ] fun q => e q v := by
    intro v
    have h1 : T' v = (rightRegularRep Γ₁ μ).integrated μ (UnitaryRep.ccToL1 μ f)
        (v : Lp ℂ 2 (quotientMeasure Γ₁ μ)) := by
      rw [hT']
      rfl
    rw [h1]
    filter_upwards [integrated_ae_eq_rconvQ Γ₁ μ f (v : Lp ℂ 2 (quotientMeasure Γ₁ μ))] with q hq
    exact hq.trans (hout _ q)
  have hHS : IsHilbertSchmidt T' := isHilbertSchmidt_of_ae_eq_dual T' e (max B 0) he hae
  have hc : IsCompactOperator T' := hHS.isCompactOperator
  have hmem : ∀ v, (fun v => T' v) v ∈ cuspidalL2 μ := fun v => (T v).2
  have hfun : (T : cuspidalL2 μ → cuspidalL2 μ) =
      Set.codRestrict (fun v => T' v) (cuspidalL2 μ) hmem :=
    funext fun v => Subtype.ext rfl
  rw [show ((cuspRep μ).integrated μ (UnitaryRep.ccToL1 μ f) : cuspidalL2 μ → cuspidalL2 μ) =
    (T : cuspidalL2 μ → cuspidalL2 μ) from rfl, hfun]
  exact hc.codRestrict hmem (isClosed_cuspidalL2 μ)
end GroundTheory.Automorphic.CuspidalSpectrum
end
end

/- Private copy of GroundTheory.Automorphic.CuspidalSpectrum.isCompactOperator_cuspRep with its own proof. -/
section
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.CuspidalSpectrum
private theorem _root_.GroundTheory.Automorphic.CuspidalSpectrum.isCompactOperator_cuspRep (f : CompactlySupportedContinuousMap (normOneGL K n) ℂ) :
    IsCompactOperator ((cuspRep μ).integrated μ (UnitaryRep.ccToL1 μ f)) :=
  Exists.elim (⟨Measure.haar, inferInstance⟩ : ∃ ν : Measure (ArchUnits K n), ν.IsHaarMeasure)
    fun ν hν => (cuspRep μ).isCompactOperator_integrated_of_approx μ (fun g _ hε =>
      (@exists_approx_bound K _ _ n μ _ ν hν g _ hε).imp fun f' hf' =>
        ⟨isCompactOperator_of_forall_norm_rconv_le μ f' hf'.1.choose hf'.1.choose_spec, hf'.2⟩) f
end GroundTheory.Automorphic.CuspidalSpectrum
end
end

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
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.archConv_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.archGroupEquiv_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.archimedeanProjection_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.finAvg_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.quotFun_mk
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.truncInfHom_apply
attribute [local simp] GroundTheory.Automorphic.FourierWhittaker.coe_blockGL
attribute [local simp] GroundTheory.Automorphic.FourierWhittaker.matEquiv_apply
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
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.listOp_nil
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.wordSum_nil
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.MultiplicityOne.coe_finProj
attribute [local simp] GroundTheory.Automorphic.MultiplicityOne.coe_levelRep_apply
attribute [local simp] GroundTheory.Automorphic.MultiplicityOne.coe_uOne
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



set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm Reduction
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
set_option maxHeartbeats 4000000
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution (V : Submodule ℂ (CuspL2 μ)) [CompleteSpace V]
    (hV : (cuspRepT μ).IsInvariant V) (hirr : ((cuspRepT μ).restrict V hV).IsIrreducible) :
    ∃ e ∈ V, e ≠ 0 ∧ IsZKFinite μ e := by
  have hVc : IsClosed (V : Set (CuspL2 μ)) := (completeSpace_coe_iff_isComplete.1 ‹_›).isClosed

  obtain ⟨U, hU, hne⟩ :=
    MultiplicityOne.exists_fixedSubspace_ne_bot (σ := (cuspRepT μ).restrict V hV) μ hirr
  obtain ⟨w₀, hw₀, hw₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  set w : CuspL2 μ := V.subtype w₀ with hwdef
  have hwV : w ∈ V := w₀.2
  have hw0 : w ≠ 0 := fun h => hw₀0 (Subtype.ext h)
  have hwU : w ∈ fixU μ U := by
    intro u hu
    have h1 := hw₀ (u : AdelicGLn.FiniteAdelicGL K n) ⟨u, hu, rfl⟩
    have h2 := congrArg Subtype.val h1
    rw [UnitaryRep.coe_restrict_apply, MultiplicityOne.finProj_eq_finOne] at h2
    exact h2

  set ν : Measure (archGroup K n) := Measure.haar
  set N : Set (archGroup K n) := {a | ‖archRepT μ a w - w‖ < ‖w‖ / 2}
  have hN : N ∈ 𝓝 (1 : archGroup K n) := by
    refine IsOpen.mem_nhds (isOpen_lt (((archRepT μ).continuous_orbit w).sub continuous_const).norm
      continuous_const) ?_
    show ‖archRepT μ 1 w - w‖ < ‖w‖ / 2
    rw [BanachRep.map_one_apply, sub_self, norm_zero]
    exact half_pos (norm_pos_iff.2 hw0)
  obtain ⟨ρ, hρ0, hρt, hρ1, hρinv, hρconj, hρN, hρexp⟩ := exists_archBump ν hN
  set κ : archGroup K n → ℂ := fun a => (ρ a : ℂ) with hκdef
  have hκ : (isExpLieAlgebra K n).IsTestFunction κ := hρt
  have hκc : Continuous κ := hκ.continuous _
  have hρc : Continuous ρ := Complex.continuous_re.comp hκc
  have hreal : ∀ a, starRingEnd ℂ (κ a) = κ a := fun a => Complex.conj_ofReal _
  have hsymm : ∀ a, κ a⁻¹ = κ a := fun a => by simp only [hκdef, hρinv]
  have hconjκ : ∀ k ∈ archCompact K n, ∀ a, κ (k * a * k⁻¹) = κ a := fun k hk a => by
    simp only [hκdef, hρconj k hk a]
  have hsupp : ∀ a, κ a ≠ 0 → ∃ X : archLie K n, a = (isExpLieAlgebra K n).expG X := fun a ha =>
    hρexp a (fun h => ha (by simp only [hκdef, h, Complex.ofReal_zero]))
  set πκ := archOp μ ν hκ

  have hπw : πκ w ≠ 0 := by
    have hi1 : Integrable (fun a => κ a • archRepT μ a w) ν :=
      integrable_smul_archRepT μ ν hκc hκ.2 w
    have hi2 : Integrable (fun a => κ a • w) ν :=
      (hκc.smul continuous_const).integrable_of_hasCompactSupport hκ.2.smul_right
    have hint1 : ∫ a, κ a ∂ν = 1 := by
      show ∫ a, ((ρ a : ℝ) : ℂ) ∂ν = 1
      rw [integral_complex_ofReal, hρ1, Complex.ofReal_one]
    have e : πκ w - w = ∫ a, κ a • (archRepT μ a w - w) ∂ν := by
      simp_rw [smul_sub]
      rw [integral_sub hi1 hi2, integral_smul_const, hint1, one_smul]
      rfl
    have hg : Integrable (fun a => ρ a * (‖w‖ / 2)) ν :=
      (hρc.mul continuous_const).integrable_of_hasCompactSupport
        ((hκ.2.comp_left (g := Complex.re) Complex.zero_re).mul_right)
    have hbound : ‖πκ w - w‖ ≤ ‖w‖ / 2 := by
      rw [e]
      calc ‖∫ a, κ a • (archRepT μ a w - w) ∂ν‖ ≤ ∫ a, ρ a * (‖w‖ / 2) ∂ν := by
            refine norm_integral_le_of_norm_le hg (Eventually.of_forall fun a => ?_)
            rw [norm_smul, hκdef, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hρ0 a)]
            by_cases ha : ρ a = 0
            · rw [ha, zero_mul, zero_mul]
            · exact mul_le_mul_of_nonneg_left (hρN a ha).le (hρ0 a)
        _ = ‖w‖ / 2 := by rw [integral_mul_const, hρ1, one_mul]
    intro h0
    rw [h0, zero_sub, norm_neg] at hbound
    have := norm_pos_iff.2 hw0
    linarith

  obtain ⟨F₀, c, hc, -, hint⟩ := exists_cc_integral_mul_eq μ ν U hU κ hκc hκ.2
  set R : CuspL2 μ →L[ℂ] CuspL2 μ := (cuspRepT μ).integrated μ (UnitaryRep.ccToL1 μ F₀)
  set P := (fixU μ U).starProjection
  have hPP : ∀ x, P (P x) = P x := fun x =>
    Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem _ x)
  have hPcomm : ∀ x, P (πκ x) = πκ (P x) := archOp_comm μ ν hκ P (starProjection_fixU_comm μ U)
  have hπfix : ∀ y ∈ fixU μ U, πκ y ∈ fixU μ U := fun y hy => by
    rw [← Submodule.starProjection_eq_self_iff, hPcomm, Submodule.starProjection_eq_self_iff.2 hy]
  set A : CuspL2 μ →L[ℂ] CuspL2 μ := R ∘L P
  have hA : ∀ x, A x = (c : ℂ) • πκ (P x) := fun x =>
    integrated_eq_smul_archOp μ ν hκ hint (Submodule.starProjection_apply_mem _ x)
  have hAc : IsCompactOperator A := (isCompactOperator_cuspRep μ F₀).comp_clm P
  set T : CuspL2 μ →L[ℂ] CuspL2 μ := A ∘L A
  have hT : ∀ x, T x = ((c : ℂ) * c) • πκ (πκ (P x)) := by
    intro x
    show A (A x) = _
    rw [hA, hA, map_smul, map_smul, hPcomm, hPP, smul_smul]
  have hTc : IsCompactOperator T := hAc.comp_clm A
  have hTsymm : ∀ x y, ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ := by
    intro x y
    rw [hT, hT, inner_smul_left, inner_smul_right, inner_archOp μ ν hκ hreal hsymm,
      inner_archOp μ ν hκ hreal hsymm, Submodule.inner_starProjection_left_eq_right, hPcomm, hPcomm]
    simp only [map_mul, Complex.conj_ofReal]

  have hπV : ∀ x ∈ V, πκ x ∈ V := by
    intro x hx
    have hQ := archOp_comm μ ν hκ V.starProjection (archRepT_comm_starProjection μ hV)
    have hx' : V.starProjection x = x := Submodule.starProjection_eq_self_iff.2 hx
    rw [← hx', ← hQ]
    exact Submodule.starProjection_apply_mem V _
  have hTV : ∀ x ∈ V, T x ∈ V := by
    intro x hx
    rw [hT]
    exact V.smul_mem _ (hπV _ (hπV _ (starProjection_fixU_mem μ hVc hV U hx)))
  have hTfix : ∀ x, T x ∈ fixU μ U := fun x => by
    rw [hT]
    exact (fixU μ U).smul_mem _ (hπfix _ (hπfix _ (Submodule.starProjection_apply_mem _ x)))
  have hTsmooth : ∀ x, (isExpLieAlgebra K n).IsSmoothVector (archRepT μ) (T x) := fun x => by
    rw [hT]
    exact ((isExpLieAlgebra K n).smoothVectors (archRepT μ)).smul_mem _
      ((isExpLieAlgebra K n).isSmoothVector_integrated (archRepT μ) ν hκ _)
  have hTk : ∀ k ∈ archCompact K n, ∀ x, archRepT μ k (T x) = T (archRepT μ k x) := by
    intro k hk x
    rw [hT, hT, map_smul, archOp_comm_archCompact μ ν hκ hconjκ hk,
      archOp_comm_archCompact μ ν hκ hconjκ hk]
    congr 3
    exact (congrArg (fun S : CuspL2 μ →L[ℂ] CuspL2 μ => S x) (starProjection_fixU_comm μ U k)).symm
  have hπ1 : ∀ g, ‖archRepT μ g‖ ≤ 1 := norm_archRepT_le μ
  have hTz : ∀ z ∈ (isExpLieAlgebra K n).centerU, ∀ v : (isExpLieAlgebra K n).smoothVectors (archRepT μ),
      ((isExpLieAlgebra K n).uAction (archRepT μ) z ⟨T v, hTsmooth v⟩ : CuspL2 μ) =
        T ((isExpLieAlgebra K n).uAction (archRepT μ) z v) := by
    intro z hz v
    have hP0 := (isExpLieAlgebra K n).isSmoothVector_of_commute (archRepT μ) P
      (starProjection_fixU_comm μ U) v.2
    have hP1 := (isExpLieAlgebra K n).isSmoothVector_integrated (archRepT μ) ν hκ (P v)
    have hP2 := (isExpLieAlgebra K n).isSmoothVector_integrated (archRepT μ) ν hκ (πκ (P v))
    have e0 : (⟨T v, hTsmooth v⟩ : (isExpLieAlgebra K n).smoothVectors (archRepT μ)) =
        ((c : ℂ) * c) • ⟨πκ (πκ (P v)), hP2⟩ := Subtype.ext (hT v)
    have e1 := (isExpLieAlgebra K n).uAction_integrated (archRepT μ) ν hπ1 hz hκ hsupp hP1
    have e2 := (isExpLieAlgebra K n).uAction_integrated (archRepT μ) ν hπ1 hz hκ hsupp hP0
    have e3 := (isExpLieAlgebra K n).uAction_of_commute (archRepT μ) P (starProjection_fixU_comm μ U) z v
    rw [e0, map_smul, Submodule.coe_smul, hT]
    congr 1
    calc ((isExpLieAlgebra K n).uAction (archRepT μ) z ⟨πκ (πκ (P v)), hP2⟩ : CuspL2 μ)
        = πκ ((isExpLieAlgebra K n).uAction (archRepT μ) z ⟨πκ (P v), hP1⟩) := e1
      _ = πκ (πκ ((isExpLieAlgebra K n).uAction (archRepT μ) z ⟨P v, hP0⟩)) :=
          congrArg (fun y => πκ y) e2
      _ = πκ (πκ (P ((isExpLieAlgebra K n).uAction (archRepT μ) z v))) := by rw [← e3]

  set TV : V →L[ℂ] V := (T ∘L V.subtypeL).codRestrict V (fun x => hTV x x.2)
  have hTVc : IsCompactOperator TV :=
    (hTc.comp_clm V.subtypeL).codRestrict (fun x => hTV x x.2) hVc
  have hTVs : (TV : V →ₗ[ℂ] V).IsSymmetric := fun x y => by
    show ⟪TV x, y⟫_ℂ = ⟪x, TV y⟫_ℂ
    rw [Submodule.coe_inner, Submodule.coe_inner]
    exact hTsymm x y
  have hTV0 : TV ≠ 0 := by
    intro h0
    have h1 : T w = 0 := by
      have h' := congrArg (fun S : V →L[ℂ] V => S ⟨w, hwV⟩) h0
      exact congrArg Subtype.val h'
    have h2 : ⟪T w, w⟫_ℂ = ((c : ℂ) * c) * ⟪πκ w, πκ w⟫_ℂ := by
      rw [hT, Submodule.starProjection_eq_self_iff.2 hwU, inner_smul_left, inner_archOp μ ν hκ hreal hsymm]
      simp only [map_mul, Complex.conj_ofReal]
      rfl
    rw [h1, inner_zero_left] at h2
    have h3 : ⟪πκ w, πκ w⟫_ℂ ≠ 0 := inner_self_ne_zero.2 hπw
    have hcc : ((c : ℂ) * c) ≠ 0 := mul_ne_zero (by exact_mod_cast hc.ne') (by exact_mod_cast hc.ne')
    exact h3 ((mul_eq_zero.1 h2.symm).resolve_left hcc)
  obtain ⟨lam, hlam, hlam0⟩ : ∃ lam, Module.End.HasEigenvalue (TV : V →ₗ[ℂ] V) lam ∧ lam ≠ 0 := by
    by_contra h
    push Not at h
    exact hTV0 ((ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero hTVc hTVs).1 h)
  obtain ⟨eV, heV⟩ := hlam.exists_hasEigenvector
  have hE := ContinuousLinearMap.finite_dimensional_eigenspace hTVc lam hlam0
  set E := Module.End.eigenspace (TV : V →ₗ[ℂ] V) lam
  set e : CuspL2 μ := V.subtype eV
  have hTe : T e = lam • e := congrArg Subtype.val (Module.End.mem_eigenspace_iff.1 heV.1)
  have he0 : e ≠ 0 := fun h => heV.2 (Subtype.ext h)
  have hs : (isExpLieAlgebra K n).IsSmoothVector (archRepT μ) e := by
    have : e = lam⁻¹ • T e := by rw [hTe, smul_smul, inv_mul_cancel₀ hlam0, one_smul]
    rw [this]
    exact ((isExpLieAlgebra K n).smoothVectors (archRepT μ)).smul_mem _ (hTsmooth e)

  set F : Submodule ℂ (CuspL2 μ) := E.map V.subtype
  have hFfd : FiniteDimensional ℂ F := inferInstance
  have hmemF : ∀ x ∈ V, T x = lam • x → x ∈ F := fun x hx hTx =>
    ⟨⟨x, hx⟩, Module.End.mem_eigenspace_iff.2 (Subtype.ext hTx), rfl⟩
  have hFV : ∀ f ∈ F, f ∈ V ∧ T f = lam • f := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨f.2, congrArg Subtype.val (Module.End.mem_eigenspace_iff.1 hf)⟩
  have hFfix : ∀ f ∈ F, f ∈ fixU μ U := fun f hf => by
    obtain ⟨-, hTf⟩ := hFV f hf
    have : f = lam⁻¹ • T f := by rw [hTf, smul_smul, inv_mul_cancel₀ hlam0, one_smul]
    rw [this]
    exact (fixU μ U).smul_mem _ (hTfix f)
  have heF : e ∈ F := ⟨eV, heV.1, rfl⟩
  have hFk : ∀ k ∈ archCompact K n, ∀ f ∈ F, archRepT μ k f ∈ F := fun k hk f hf => by
    obtain ⟨hfV, hTf⟩ := hFV f hf
    refine hmemF _ (by rw [archRepT_apply]; exact hV _ _ hfV) ?_
    rw [← hTk k hk, hTf, map_smul]
  refine ⟨e, eV.2, he0, hs, ?_, ?_⟩
  ·
    have : CompactSpace (AdelicGLn.integralFiniteGL K n) :=
      isCompact_iff_compactSpace.1 (AdelicGLn.isCompact_integralFiniteGL K n)
    have : Finite (AdelicGLn.integralFiniteGL K n ⧸ U) := Subgroup.quotient_finite_of_isOpen U hU
    set S : Submodule ℂ (CuspL2 μ) := ⨆ q : AdelicGLn.integralFiniteGL K n ⧸ U,
      F.map ((cuspRepT μ (finOne K n q.out) : CuspL2 μ →L[ℂ] CuspL2 μ) : CuspL2 μ →ₗ[ℂ] CuspL2 μ)
    have : FiniteDimensional ℂ S := Submodule.finiteDimensional_iSup _
    refine Submodule.finiteDimensional_of_le (Submodule.span_le.2 ?_ : _ ≤ S)
    rintro _ ⟨k, rfl⟩
    set k₁ := archPart (k : AdelicGLn.AdelicGL K n)
    have hk₁ : k₁ ∈ archCompact K n := archPart_mem_archCompact k.2
    have hk₂ : AutomorphicForm.finPart (k : AdelicGLn.AdelicGL K n) ∈ AdelicGLn.integralFiniteGL K n :=
      finPart_mem_integralFiniteGL k.2
    set k₂ : AdelicGLn.integralFiniteGL K n := ⟨_, hk₂⟩
    have h1 : ((archP K n k₁ : normOneGL K n) : AdelicGLn.AdelicGL K n) = infEmb K n k₁ :=
      congrArg Subtype.val (archimedeanProjection_maximalCompact ⟨k₁, hk₁⟩)
    have hdec : (⟨k, Reduction.maxCompact_le_normOneGL k.2⟩ : normOneGL K n) =
        finOne K n k₂ * archP K n k₁ := by
      rw [finOne_archP_comm]
      ext1
      rw [Subgroup.coe_mul, h1, coe_finOne]
      exact (infEmb_archPart_mul_finEmb_finPart (k : AdelicGLn.AdelicGL K n)).symm
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul U k₂
    have hf : archRepT μ k₁ e ∈ F := hFk k₁ hk₁ e heF
    show cuspRepT μ _ e ∈ S
    rw [hdec, UnitaryRep.map_mul_apply]
    have e4 : cuspRepT μ (finOne K n k₂) (archRepT μ k₁ e) =
        cuspRepT μ (finOne K n (QuotientGroup.mk k₂ : AdelicGLn.integralFiniteGL K n ⧸ U).out)
          (archRepT μ k₁ e) := by
      rw [hh, map_mul, UnitaryRep.map_mul_apply, hFfix _ hf h h.2]
    rw [show cuspRepT μ (archP K n k₁) e = archRepT μ k₁ e from rfl, e4]
    exact Submodule.mem_iSup_of_mem (QuotientGroup.mk k₂ : AdelicGLn.integralFiniteGL K n ⧸ U)
      ⟨_, hf, rfl⟩
  ·
    set W := Submodule.span ℂ ((fun z => (isExpLieAlgebra K n).uAction (archRepT μ) z ⟨e, hs⟩) ''
      ((isExpLieAlgebra K n).centerU : Set (UEnv K n)))
    have hle : W.map ((isExpLieAlgebra K n).smoothVectors (archRepT μ)).subtype ≤ F := by
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      refine hmemF _ (uAction_mem μ hVc hV z ⟨e, hs⟩ eV.2) ?_
      have e5 : (⟨T e, hTsmooth e⟩ : (isExpLieAlgebra K n).smoothVectors (archRepT μ)) =
          lam • ⟨e, hs⟩ := Subtype.ext hTe
      have := hTz z hz ⟨e, hs⟩
      rw [e5, map_smul] at this
      exact this.symm
    have : FiniteDimensional ℂ (W.map ((isExpLieAlgebra K n).smoothVectors (archRepT μ)).subtype) :=
      Submodule.finiteDimensional_of_le hle
    exact LinearEquiv.finiteDimensional
      (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) W).symm
end GroundTheory.Automorphic.CuspidalSpectrum
