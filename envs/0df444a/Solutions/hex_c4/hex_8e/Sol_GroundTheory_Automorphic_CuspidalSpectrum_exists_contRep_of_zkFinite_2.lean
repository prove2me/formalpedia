-- Prove2me | solution 2 for GroundTheory.Automorphic.CuspidalSpectrum.exists_contRep_of_zkFinite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T00:18:31.048624+00:00
-- url     : https://prove2.me/submissions/d418ec5d-6af8-4dd6-811f-6d9a2966ff4c

import Mathlib
import Definitions.hex_bb.hex_6e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsIsOpenForallCuspRepTFinOneEq
import Definitions.hex_b4.hex_b2.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsMeasure
import Definitions.hex_f1.hex_76.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsArchConv
import Definitions.hex_a0.hex_0f.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_DecayUniform
import Definitions.hex_4b.hex_d5.Def_GroundTheory_AutomorphicForms_GKModules_VectorKernel
import Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
import Definitions.hex_13.hex_a6.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsContinuous
import Theorems.hex_7f.hex_12.Thm_GroundTheory_Automorphic_CuspidalSpectrum_rconv_mul_of_left_inv
import Theorems.hex_bd.hex_74.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archimedeanProjection_maximalCompact
import Theorems.hex_b2.hex_75.Thm_GroundTheory_Automorphic_CuspidalSpectrum_IsContRep_of_eq
import Theorems.hex_69.hex_1c.Thm_GroundTheory_Automorphic_CuspidalSpectrum_IsContRep_of_eq_fun
import Theorems.hex_64.hex_a5.Thm_GroundTheory_Automorphic_CuspidalSpectrum_smul_comb
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_86.hex_7e.Thm_GroundTheory_Automorphic_AutomorphicForm_IsSmoothKZ_uAction
import Theorems.hex_6c.hex_12.Thm_GroundTheory_Automorphic_AutomorphicForm_coe_parGL
import Theorems.hex_10.hex_5e.Thm_GroundTheory_Automorphic_AutomorphicForm_complexCompM_apply
import Theorems.hex_7f.hex_59.Thm_GroundTheory_Automorphic_AutomorphicForm_complexComp_apply
import Theorems.hex_d3.hex_ad.Thm_GroundTheory_Automorphic_AutomorphicForm_exists_archCartanData
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra
import Theorems.hex_7e.hex_79.Thm_GroundTheory_Automorphic_AutomorphicForm_matHom_apply
import Theorems.hex_c2.hex_17.Thm_GroundTheory_Automorphic_AutomorphicForm_mat_lieStar
import Theorems.hex_ec.hex_33.Thm_GroundTheory_Automorphic_AutomorphicForm_realCompM_apply
import Theorems.hex_37.hex_21.Thm_GroundTheory_Automorphic_AutomorphicForm_realComp_apply
import Theorems.hex_98.hex_e4.Thm_GroundTheory_Automorphic_BanachRep_comp_apply
import Theorems.hex_78.hex_a6.Thm_GroundTheory_Automorphic_BanachRep_continuous_orbit
import Theorems.hex_a9.hex_4f.Thm_GroundTheory_Automorphic_CuspidalSpectrum_HasGrowth_add
import Theorems.hex_9a.hex_26.Thm_GroundTheory_Automorphic_CuspidalSpectrum_IsContRep_add
import Theorems.hex_7c.hex_c2.Thm_GroundTheory_Automorphic_CuspidalSpectrum_IsContRep_smul
import Theorems.hex_83.hex_27.Thm_GroundTheory_Automorphic_CuspidalSpectrum_IsContRep_unique
import Theorems.hex_9b.hex_3c.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archConv_apply
import Theorems.hex_79.hex_65.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archGroupEquiv_apply
import Theorems.hex_fd.hex_a6.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archimedeanProjection_apply
import Theorems.hex_34.hex_bc.Thm_GroundTheory_Automorphic_CuspidalSpectrum_exists_cc_integral_mul_eq
import Theorems.hex_f6.hex_82.Thm_GroundTheory_Automorphic_CuspidalSpectrum_exists_isOpen_forall_cuspRepT_finOne_eq
import Theorems.hex_4d.hex_96.Thm_GroundTheory_Automorphic_CuspidalSpectrum_exists_norm_rconv_le_uniform
import Theorems.hex_f4.hex_97.Thm_GroundTheory_Automorphic_CuspidalSpectrum_exists_real_parts_of_isTestFunction
import Theorems.hex_52.hex_d1.Thm_GroundTheory_Automorphic_CuspidalSpectrum_finAvg_apply
import Theorems.hex_0b.hex_55.Thm_GroundTheory_Automorphic_CuspidalSpectrum_finAvg_eq_self
import Theorems.hex_ec.hex_42.Thm_GroundTheory_Automorphic_CuspidalSpectrum_inner_integrated_ccToL1_eq
import Theorems.hex_4c.hex_5c.Thm_GroundTheory_Automorphic_CuspidalSpectrum_integrable_smul_archProj
import Theorems.hex_1e.hex_13.Thm_GroundTheory_Automorphic_CuspidalSpectrum_integrable_smul_archRepT
import Theorems.hex_19.hex_16.Thm_GroundTheory_Automorphic_CuspidalSpectrum_integral_map_val
import Theorems.hex_2d.hex_89.Thm_GroundTheory_Automorphic_CuspidalSpectrum_integral_rconv_unip_eq_zero
import Theorems.hex_19.hex_63.Thm_GroundTheory_Automorphic_CuspidalSpectrum_integrated_archConv
import Theorems.hex_9e.hex_98.Thm_GroundTheory_Automorphic_CuspidalSpectrum_isHaarMeasure_map_val
import Theorems.hex_12.hex_de.Thm_GroundTheory_Automorphic_CuspidalSpectrum_quotFun_mk
import Theorems.hex_42.hex_7b.Thm_GroundTheory_Automorphic_CuspidalSpectrum_toLp_mem
import Theorems.hex_1a.hex_7d.Thm_GroundTheory_Automorphic_CuspidalSpectrum_truncInfHom_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_53.hex_7d.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_dualComp
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_52.hex_ca.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightTranslateEnd
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
import Theorems.hex_20.hex_f1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_exists_integrated_eq_of_zkFinite
import Theorems.hex_e6.hex_d9.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_lieEquiv_apply
import Theorems.hex_56.hex_c1.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_add
import Theorems.hex_2a.hex_17.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_smul
import Theorems.hex_94.hex_6c.Thm_GroundTheory_Automorphic_Reduction_HasFiniteContent_smul
import Theorems.hex_3c.hex_59.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_castSucc
import Theorems.hex_04.hex_0b.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_last
import Theorems.hex_14.hex_cc.Thm_GroundTheory_Automorphic_Reduction_coe_blockOneHom
import Theorems.hex_2d.hex_d9.Thm_GroundTheory_Automorphic_Reduction_coe_diagUnits
import Theorems.hex_74.hex_aa.Thm_GroundTheory_Automorphic_Reduction_finAt_apply
import Theorems.hex_a0.hex_32.Thm_GroundTheory_Automorphic_Reduction_finEval_apply
import Theorems.hex_47.hex_cb.Thm_GroundTheory_Automorphic_Reduction_glNormOneSplitting_symm_apply
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
import Theorems.hex_d1.hex_45.Thm_GroundTheory_Automorphic_Reduction_infEval_apply
import Theorems.hex_4b.hex_35.Thm_GroundTheory_Automorphic_Reduction_isFiniteMeasure_quotientMeasure
import Theorems.hex_71.hex_28.Thm_GroundTheory_Automorphic_Reduction_maxCompact_le_normOneGL
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_a1.hex_00.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernelC_apply
import Theorems.hex_e8.hex_2a.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernel_mk
import Theorems.hex_f8.hex_c6.Thm_GroundTheory_Automorphic_RightCosetSpace_rconvCLM_apply
import Theorems.hex_dc.hex_fb.Thm_GroundTheory_Automorphic_RightCosetSpace_rconvQ_mk
import Theorems.hex_da.hex_3b.Thm_GroundTheory_Automorphic_RightCosetSpace_rightRegular_apply
import Theorems.hex_a9.hex_c0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_add
import Theorems.hex_d1.hex_49.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_smul
import Theorems.hex_39.hex_ad.Thm_GroundTheory_Automorphic_Sobolev_IsEllipticAt_add
import Theorems.hex_8e.hex_bc.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_add
import Theorems.hex_00.hex_bd.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_smul
import Theorems.hex_0f.hex_c5.Thm_GroundTheory_Automorphic_Sobolev_OpBound_add
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_72.hex_ec.Thm_GroundTheory_Automorphic_UnitaryRep_directSum_apply
import Theorems.hex_37.hex_7b.Thm_GroundTheory_Automorphic_altSum_zero
import Theorems.hex_ad.hex_41.Thm_GroundTheory_Automorphic_coe_diagConj
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_e5.hex_41.Thm_GroundTheory_Automorphic_diagUnipotentHomeomorph_apply
import Theorems.hex_a4.hex_54.Thm_GroundTheory_Automorphic_iwasawaDelta_one
import Theorems.hex_b7.hex_a6.Thm_GroundTheory_Global_IdeleClassGroup_ideleModule_mk
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_c7.hex_30.Thm_GroundTheory_Global_IdeleGroup_coe_standardOpenSubgroupEquiv_symm_apply
import Theorems.hex_f7.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_unitsToUnits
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
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_17.hex_07.Thm_GroundTheory_Global_coe_integerEquivAdicCompletionIntegers
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_82.hex_4c.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleAF___apply_0fa2faffbe47
import Theorems.hex_0f.hex_e2.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleAF___apply_16e664742fa4
import Theorems.hex_90.hex_b7.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleCusp___apply_c87066abd8e3
import Theorems.hex_5a.hex_3a.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleCusp___apply_e8d47a35f116
import Theorems.hex_10.hex_f2.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_07c502f74a67
import Theorems.hex_2f.hex_f6.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_8b9feb6314fb
import Theorems.hex_22.hex_07.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
import Theorems.hex_44.hex_1d.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
import Theorems.hex_4f.hex_fd.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
import Theorems.hex_59.hex_ff.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a
import Definitions.hex_e9.hex_10.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsBase
import Definitions.hex_90.hex_02.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_IsHilbertSchmidtOfAeEqDual
import Definitions.hex_61.hex_5d.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsContRep
import Theorems.hex_e9.hex_b0.Thm_GroundTheory_Automorphic_RightCosetSpace_continuous_rconv
import Theorems.hex_46.hex_51.Thm_GroundTheory_Automorphic_RightCosetSpace_integrated_ae_eq_rconvQ
import Definitions.hex_19.hex_e9.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_FixedOpen
import Theorems.hex_bd.hex_c9.Thm_GroundTheory_Automorphic_UnitaryRep_comp_integrated_of_mem_intertwiners

/- Private copy of GroundTheory.Automorphic.CuspidalSpectrum.isContRep_rconv with its own proof. -/
section
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.coe_parGL
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.complexCompM_apply
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.complexComp_apply
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.matHom_apply
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.mat_lieStar
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.realCompM_apply
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.realComp_apply
attribute [local simp] GroundTheory.Automorphic.BanachRep.comp_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.archConv_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.archimedeanProjection_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.finAvg_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.truncInfHom_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.AdL_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.Ad_one
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_Ad
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_bracket
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightDerivEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightTranslateEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.derivLie_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.lieEquiv_apply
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
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.diagUnipotentHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.iwasawaDelta_one
attribute [local simp] GroundTheory.Global.IdeleClassGroup.ideleModule_mk
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_standardOpenSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_unitsToUnits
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
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.coe_integerEquivAdicCompletionIntegers
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleAF___apply_0fa2faffbe47
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleAF___apply_16e664742fa4
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleCusp___apply_c87066abd8e3
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleCusp___apply_e8d47a35f116
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_07c502f74a67
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_8b9feb6314fb
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a


attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.quotFun_mk

set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open scoped InnerProductSpace
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm RightCosetSpace Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => Reduction.rationalGLOne K n
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
variable {μ}
variable (μ)
namespace GroundTheory.Automorphic.CuspidalSpectrum
private theorem _root_.GroundTheory.Automorphic.CuspidalSpectrum.isContRep_rconv (f : CompactlySupportedContinuousMap (normOneGL K n) ℂ)
    (φ : Lp ℂ 2 (quotientMeasure Γ₁ μ)) :
    IsContRep μ ((rightRegularRep Γ₁ μ).integrated μ (UnitaryRep.ccToL1 μ f) φ)
      (rconv Γ₁ μ f φ) := by
  have := isFiniteMeasure_quotientMeasure (K := K) (n := n) μ
  refine ⟨continuous_rconv Γ₁ μ f φ, fun γ hγ y => rconv_mul_left Γ₁ μ f φ hγ y, ?_⟩
  filter_upwards [(quasiMeasurePreserving_mk Γ₁ μ).ae_eq_comp (integrated_ae_eq_rconvQ Γ₁ μ f φ)]
    with y hy
  simp only [Function.comp_apply] at hy
  rw [hy, rconvQ_mk]
end GroundTheory.Automorphic.CuspidalSpectrum
end
end

/- Private copy of GroundTheory.Automorphic.CuspidalSpectrum.toLp_mem_intertwiners with its own proof. -/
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
open scoped InnerProductSpace
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm RightCosetSpace Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => Reduction.rationalGLOne K n
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.CuspidalSpectrum
private theorem _root_.GroundTheory.Automorphic.CuspidalSpectrum.toLp_mem_intertwiners : toLp μ ∈ (cuspRepT μ).intertwiners (rightRegularRep Γ₁ μ) :=
  fun _ _ => rfl
end GroundTheory.Automorphic.CuspidalSpectrum
end
end

/- Private copy of GroundTheory.Automorphic.CuspidalSpectrum.toLp_integrated with its own proof. -/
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
open scoped InnerProductSpace
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm RightCosetSpace Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => Reduction.rationalGLOne K n
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.CuspidalSpectrum
private theorem _root_.GroundTheory.Automorphic.CuspidalSpectrum.toLp_integrated (f : normOneGL K n →₁[μ] ℂ) (v : CuspL2 μ) :
    toLp μ ((cuspRepT μ).integrated μ f v) = (rightRegularRep Γ₁ μ).integrated μ f (toLp μ v) :=
  congrArg (fun T => T v)
    (UnitaryRep.comp_integrated_of_mem_intertwiners (cuspRepT μ) μ (toLp_mem_intertwiners μ) f)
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
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.coe_parGL
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.complexCompM_apply
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.complexComp_apply
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.matHom_apply
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.mat_lieStar
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.realCompM_apply
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.realComp_apply
attribute [local simp] GroundTheory.Automorphic.BanachRep.comp_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.archConv_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.archGroupEquiv_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.archimedeanProjection_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.finAvg_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.quotFun_mk
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.truncInfHom_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.AdL_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.Ad_one
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_Ad
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_bracket
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_dualComp
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightDerivEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightTranslateEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.derivLie_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.lieEquiv_apply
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
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.diagUnipotentHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.iwasawaDelta_one
attribute [local simp] GroundTheory.Global.IdeleClassGroup.ideleModule_mk
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_standardOpenSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_unitsToUnits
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
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.coe_integerEquivAdicCompletionIntegers
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleAF___apply_0fa2faffbe47
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleAF___apply_16e664742fa4
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleCusp___apply_c87066abd8e3
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleCusp___apply_e8d47a35f116
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_07c502f74a67
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_8b9feb6314fb
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a



set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open scoped InnerProductSpace
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm RightCosetSpace Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => Reduction.rationalGLOne K n
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
variable (ν : Measure (archGroup K n)) [ν.IsHaarMeasure]
set_option maxHeartbeats 1000000
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution (v : CuspL2 μ)
    (hs : (isExpLieAlgebra K n).IsSmoothVector (archRepT μ) v)
    (hK : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k :
      (Reduction.maxCompact : Subgroup (AdelicGLn.AdelicGL K n)) =>
        cuspRepT μ ⟨k, Reduction.maxCompact_le_normOneGL k.2⟩ v)))
    (hZ : FiniteDimensional ℂ (Submodule.span ℂ ((fun z => (isExpLieAlgebra K n).uAction (archRepT μ) z
      ⟨v, hs⟩) '' ((isExpLieAlgebra K n).centerU : Set _)))) :
    ∃ (κ : archGroup K n → ℂ) (U : Subgroup (AdelicGLn.integralFiniteGL K n)) (Φ : normOneGL K n → ℂ)
      (C : ℝ), (isExpLieAlgebra K n).IsTestFunction κ ∧ (archRepT μ).integrated ν κ v = v ∧
      IsOpen (U : Set (AdelicGLn.integralFiniteGL K n)) ∧
      IsContRep μ (toLp μ v) Φ ∧ (∀ y, ‖Φ y‖ ≤ C) ∧
      (∀ u ∈ U, ∀ x, Φ (x * finOne K n u) = Φ x) ∧
      ∀ r : ℕ, 0 < r → r < n → ∀ x : normOneGL K n,
        ∫ X in unipFundamentalDomain K n r, Φ (unipOne K n r X * x) ∂unipMeasure K n r = 0 := by
  have := isFiniteMeasure_quotientMeasure (K := K) (n := n) μ

  have hKarch : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : archCompact K n =>
      archRepT μ (k : archGroup K n) v)) := by
    have hle : Set.range (fun k : archCompact K n => archRepT μ (k : archGroup K n) v) ⊆
        Set.range fun k : (Reduction.maxCompact : Subgroup (AdelicGLn.AdelicGL K n)) =>
          cuspRepT μ ⟨k, Reduction.maxCompact_le_normOneGL k.2⟩ v := by
      rintro _ ⟨k, rfl⟩
      exact ⟨⟨_, k.2⟩, (congrArg (fun g => cuspRepT μ g v) (archimedeanProjection_maximalCompact k)).symm⟩
    exact Submodule.finiteDimensional_of_le (Submodule.span_mono hle)

  obtain ⟨d, b, ε, B, hε, horth, hsymm, hinv, hKc⟩ := exists_archCartanData K n
  obtain ⟨κ, hκt, -, hκv⟩ := (isExpLieAlgebra K n).exists_integrated_eq_of_zkFinite (archRepT μ) ν
    (archCompact K n) B b ε hε horth hsymm hinv hKc ⟨v, hs⟩ hKarch hZ Filter.univ_mem

  obtain ⟨U, hU, hUv⟩ := exists_isOpen_forall_cuspRepT_finOne_eq μ v hK

  obtain ⟨F₀, c, hc, hF₀U, hF₀⟩ := exists_cc_integral_mul_eq μ ν U hU κ hκt.continuous hκt.2
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  have hint : Integrable (fun a => κ a • archRepT μ a v) ν :=
    integrable_smul_archRepT μ ν hκt.continuous hκt.2 v

  have hRv : (cuspRepT μ).integrated μ (UnitaryRep.ccToL1 μ F₀) v = (c : ℂ) • v := by
    refine ext_inner_left ℂ fun w => ?_
    have hΘc : Continuous fun x : normOneGL K n => ⟪w, cuspRepT μ x v⟫_ℂ :=
      continuous_const.inner ((cuspRepT μ).continuous_orbit v)
    have hΘU : ∀ u ∈ U, ∀ x, ⟪w, cuspRepT μ (x * finOne K n u) v⟫_ℂ = ⟪w, cuspRepT μ x v⟫_ℂ :=
      fun u hu x => congrArg (fun z => ⟪w, z⟫_ℂ)
        (((cuspRepT μ).map_mul_apply x _ v).trans (congrArg (fun z => cuspRepT μ x z) (hUv u hu)))
    have e1 : ∫ a, κ a * ⟪w, cuspRepT μ (archP K n a) v⟫_ℂ ∂ν = ⟪w, v⟫_ℂ :=
      calc ∫ a, κ a * ⟪w, cuspRepT μ (archP K n a) v⟫_ℂ ∂ν
          = ∫ a, ⟪w, κ a • archRepT μ a v⟫_ℂ ∂ν :=
            integral_congr_ae (Eventually.of_forall fun a =>
              (inner_smul_right w (archRepT μ a v) (κ a)).symm)
        _ = ⟪w, (archRepT μ).integrated ν κ v⟫_ℂ := integral_inner hint w
        _ = ⟪w, v⟫_ℂ := congrArg (fun z => ⟪w, z⟫_ℂ) hκv
    calc ⟪w, (cuspRepT μ).integrated μ (UnitaryRep.ccToL1 μ F₀) v⟫_ℂ
        = ∫ g, F₀ g * ⟪w, cuspRepT μ g v⟫_ℂ ∂μ := inner_integrated_ccToL1_eq (cuspRepT μ) μ F₀ w v
      _ = (c : ℂ) * ∫ a, κ a * ⟪w, cuspRepT μ (archP K n a) v⟫_ℂ ∂ν := hF₀ _ hΘc hΘU
      _ = (c : ℂ) * ⟪w, v⟫_ℂ := congrArg (fun t => (c : ℂ) * t) e1
      _ = ⟪w, (c : ℂ) • v⟫_ℂ := (inner_smul_right w v (c : ℂ)).symm

  have hsub : ∀ f : CompactlySupportedContinuousMap (normOneGL K n) ℂ,
      (rightRegularRep Γ₁ μ).integrated μ (UnitaryRep.ccToL1 μ f) (toLp μ v) =
        toLp μ ((cuspRepT μ).integrated μ (UnitaryRep.ccToL1 μ f) v) := fun f =>
    (toLp_integrated μ (UnitaryRep.ccToL1 μ f) v).symm
  have hrep0 : IsContRep μ ((c : ℂ) • toLp μ v) (rconv Γ₁ μ F₀ (toLp μ v)) :=
    (isContRep_rconv μ F₀ (toLp μ v)).of_eq
      ((hsub F₀).trans ((congrArg (toLp μ) hRv).trans ((toLp μ).map_smul (c : ℂ) v)))
  have hcancel : ∀ x : Lp ℂ 2 (quotientMeasure Γ₁ μ), (c : ℂ)⁻¹ • (c : ℂ) • x = x := fun x => by
    rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : normOneGL K n → ℂ,
      Φ = (c : ℂ)⁻¹ • rconv Γ₁ μ F₀ (toLp μ v) := ⟨_, rfl⟩
  have hrep : IsContRep μ (toLp μ v) Φ :=
    ((hrep0.smul (c : ℂ)⁻¹).of_eq (hcancel _)).of_eq_fun hΦ.symm

  obtain ⟨βr, βi, hr, hrc, hru, hi, hic, hiu, hκβ⟩ := exists_real_parts_of_isTestFunction hκt
  obtain ⟨νA, hνA⟩ : ∃ νA : Measure (ArchUnits K n),
      νA = ν.map (fun a : archGroup K n => (a : ArchUnits K n)) := ⟨_, rfl⟩
  have : νA.IsHaarMeasure := hνA ▸ isHaarMeasure_map_val ν
  obtain ⟨Br, hBr⟩ := exists_norm_rconv_le_uniform μ νA hr hrc hru U hU F₀
  obtain ⟨Bi, hBi⟩ := exists_norm_rconv_le_uniform μ νA hi hic hiu U hU F₀
  obtain ⟨fr, hfr⟩ : ∃ fr, fr = archConv νA hr.continuous hrc hru (finAvg U hU F₀) := ⟨_, rfl⟩
  obtain ⟨fi, hfi⟩ : ∃ fi, fi = archConv νA hi.continuous hic hiu (finAvg U hU F₀) := ⟨_, rfl⟩
  have hfin : (cuspRepT μ).integrated μ (UnitaryRep.ccToL1 μ (finAvg U hU F₀)) v = (c : ℂ) • v :=
    (congrArg (fun g => (cuspRepT μ).integrated μ (UnitaryRep.ccToL1 μ g) v)
      (finAvg_eq_self U hU hF₀U)).trans hRv
  have hpart : ∀ {β : ArchMatrix K n → ℝ} (hβ : Continuous β) (hβc : HasCompactSupport β)
      (hβu : tsupport β ⊆ Set.range (Units.val : ArchUnits K n → ArchMatrix K n)),
      (cuspRepT μ).integrated μ (UnitaryRep.ccToL1 μ (archConv νA hβ hβc hβu (finAvg U hU F₀))) v =
        ∫ A, (β A : ℂ) • cuspRepT μ (archProj K n A) ((c : ℂ) • v) ∂νA := by
    intro β hβ hβc hβu
    exact (integrated_archConv (cuspRepT μ) μ νA hβ hβc hβu (finAvg U hU F₀) v).trans
      (integral_congr_ae (Eventually.of_forall fun A =>
        congrArg (fun z => (β A : ℂ) • cuspRepT μ (archProj K n A) z) hfin))
  have hIr := integrable_smul_archProj (cuspRepT μ) νA hr.continuous hrc hru ((c : ℂ) • v)
  have hIi := integrable_smul_archProj (cuspRepT μ) νA hi.continuous hic hiu ((c : ℂ) • v)
  have hpt : ∀ A : ArchUnits K n, (βr A : ℂ) • cuspRepT μ (archProj K n A) ((c : ℂ) • v) +
      Complex.I • ((βi A : ℂ) • cuspRepT μ (archProj K n A) ((c : ℂ) • v)) =
        (c : ℂ) • (((βr A : ℂ) + (βi A : ℂ) * Complex.I) • cuspRepT μ (archProj K n A) v) := by
    intro A
    have hms : cuspRepT μ (archProj K n A) ((c : ℂ) • v) = (c : ℂ) • cuspRepT μ (archProj K n A) v :=
      (cuspRepT μ (archProj K n A)).map_smul (c : ℂ) v
    exact (congrArg₂ (fun s t => (βr A : ℂ) • s + Complex.I • ((βi A : ℂ) • t)) hms hms).trans
      (smul_comb _ _ _ _)
  have hcomb : (cuspRepT μ).integrated μ (UnitaryRep.ccToL1 μ fr) v +
      Complex.I • (cuspRepT μ).integrated μ (UnitaryRep.ccToL1 μ fi) v = (c : ℂ) • v := by
    have e1 : (cuspRepT μ).integrated μ (UnitaryRep.ccToL1 μ fr) v +
        Complex.I • (cuspRepT μ).integrated μ (UnitaryRep.ccToL1 μ fi) v =
        ∫ A, (βr A : ℂ) • cuspRepT μ (archProj K n A) ((c : ℂ) • v) ∂νA +
          Complex.I • ∫ A, (βi A : ℂ) • cuspRepT μ (archProj K n A) ((c : ℂ) • v) ∂νA := by
      rw [hfr, hfi]
      exact congrArg₂ (fun s t => s + Complex.I • t) (hpart hr.continuous hrc hru)
        (hpart hi.continuous hic hiu)
    have e2 : ∫ A, (βr A : ℂ) • cuspRepT μ (archProj K n A) ((c : ℂ) • v) ∂νA +
          Complex.I • ∫ A, (βi A : ℂ) • cuspRepT μ (archProj K n A) ((c : ℂ) • v) ∂νA =
        ∫ A, (c : ℂ) • (((βr A : ℂ) + (βi A : ℂ) * Complex.I) • cuspRepT μ (archProj K n A) v) ∂νA :=
      (congrArg (fun s => ∫ A, (βr A : ℂ) • cuspRepT μ (archProj K n A) ((c : ℂ) • v) ∂νA + s)
        (integral_smul Complex.I _).symm).trans
        ((integral_add hIr (hIi.smul Complex.I)).symm.trans
          (integral_congr_ae (Eventually.of_forall hpt)))
    have e3 : ∫ A, (c : ℂ) • (((βr A : ℂ) + (βi A : ℂ) * Complex.I) • cuspRepT μ (archProj K n A) v) ∂νA =
        ∫ a, (c : ℂ) • (κ a • archRepT μ a v) ∂ν := by
      rw [hνA]
      refine (integral_map_val ν (fun A => (c : ℂ) • (((βr A : ℂ) + (βi A : ℂ) * Complex.I) •
        cuspRepT μ (archProj K n A) v))).trans ?_
      exact integral_congr_ae (Eventually.of_forall fun a =>
        congrArg (fun t => (c : ℂ) • (t • archRepT μ a v)) (hκβ a).symm)
    have e4 : ∫ a, (c : ℂ) • (κ a • archRepT μ a v) ∂ν = (c : ℂ) • v :=
      (integral_smul (c : ℂ) _).trans (congrArg (fun z => (c : ℂ) • z) hκv)
    exact e1.trans (e2.trans (e3.trans e4))
  have hrepr : IsContRep μ ((c : ℂ) • toLp μ v)
      (rconv Γ₁ μ fr (toLp μ v) + Complex.I • rconv Γ₁ μ fi (toLp μ v)) := by
    refine ((isContRep_rconv μ fr (toLp μ v)).add
      ((isContRep_rconv μ fi (toLp μ v)).smul Complex.I)).of_eq ?_
    refine (congrArg₂ (fun s t => s + Complex.I • t) (hsub fr) (hsub fi)).trans ?_
    refine ((congrArg (fun t => toLp μ ((cuspRepT μ).integrated μ (UnitaryRep.ccToL1 μ fr) v) + t)
      ((toLp μ).map_smul Complex.I ((cuspRepT μ).integrated μ (UnitaryRep.ccToL1 μ fi) v)).symm).trans
      ((toLp μ).map_add _ _).symm).trans ?_
    exact (congrArg (toLp μ) hcomb).trans ((toLp μ).map_smul (c : ℂ) v)
  have hΦ2 : Φ = (c : ℂ)⁻¹ • (rconv Γ₁ μ fr (toLp μ v) + Complex.I • rconv Γ₁ μ fi (toLp μ v)) :=
    hrep.unique ((hrepr.smul (c : ℂ)⁻¹).of_eq (hcancel _))
  refine ⟨κ, U, Φ, ‖(c : ℂ)⁻¹‖ * (Br * ‖toLp μ v‖ + Bi * ‖toLp μ v‖), hκt, hκv, hU, hrep,
    fun y => ?_, ?_, ?_⟩
  · have h1 := hBr _ (toLp_mem μ v) y
    have h2 := hBi _ (toLp_mem μ v) y
    rw [← hfr] at h1
    rw [← hfi] at h2
    rw [hΦ2]
    show ‖(c : ℂ)⁻¹ • (rconv Γ₁ μ fr (toLp μ v) y + Complex.I • rconv Γ₁ μ fi (toLp μ v) y)‖ ≤ _
    rw [norm_smul]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h1 ?_)) (norm_nonneg _)
    rw [norm_smul, Complex.norm_I, one_mul]
    exact h2
  · intro u hu x
    rw [hΦ]
    simp only [Pi.smul_apply]
    congr 1
    refine rconv_mul_of_left_inv μ (fun z => ?_) _ x
    rw [← map_inv]
    exact hF₀U _ (U.inv_mem hu) z
  · intro r hr0 hrn x
    rw [hΦ]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [integral_const_mul, integral_rconv_unip_eq_zero μ F₀ (toLp_mem μ v) hr0 hrn x, mul_zero]
end GroundTheory.Automorphic.CuspidalSpectrum
