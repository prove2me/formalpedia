-- Prove2me | solution 1 for GlobalTheory.HCF.Decay.oneRoot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:12:03.872616+00:00
-- url     : https://prove2.me/submissions/8fb27d79-8226-4a34-aa4e-8e1a796a85b3

import Mathlib
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_fe.hex_84.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsNormRconvLeSiegel
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Definitions.hex_7c.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjFiniteUnipotentMemOpenSubgroupStatement
import Definitions.hex_9a.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalNormLeOfAlternatingSumScaledUnipFDStatement
import Definitions.hex_43.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReproducingIdentityExtendsHarishChandraSpanStatement
import Definitions.hex_f6.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitOneAddOfSqStatement
import Definitions.hex_e7.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormToLMapPInfLeStatement
import Definitions.hex_4a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightLeOfIsCompactStatement
import Definitions.hex_4c.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalRapidDecayOneSimpleRoot
import Theorems.hex_05.hex_9d.Thm_GlobalTheory_HCF_Decay_meanIter
import Theorems.hex_94.hex_6f.Thm_GlobalTheory_HCF_Decay_reproSpan
import Theorems.hex_da.hex_fd.Thm_GlobalTheory_HCF_Decay_diffInt
import Theorems.hex_31.hex_23.Thm_GlobalTheory_HCF_Decay_normTransfer
import Theorems.hex_42.hex_bd.Thm_GlobalTheory_HCF_Decay_heightBound
import Theorems.hex_66.hex_22.Thm_GlobalTheory_HCF_Decay_span_left
import Theorems.hex_fc.hex_4e.Thm_GlobalTheory_HCF_Decay_span_right
import Theorems.hex_c2.hex_48.Thm_GlobalTheory_HCF_Decay_span_cont
import Theorems.hex_7a.hex_ce.Thm_GlobalTheory_HCF_Decay_conjY_apply
import Theorems.hex_8b.hex_03.Thm_GlobalTheory_HCF_Decay_conjY_mul
import Theorems.hex_82.hex_85.Thm_GlobalTheory_HCF_Decay_conjY_truncInf
import Theorems.hex_e7.hex_ec.Thm_GlobalTheory_HCF_Decay_conj_unip_eq
import Theorems.hex_58.hex_2c.Thm_GlobalTheory_HCF_Decay_val_map_conj_unip
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_fd.hex_8b.Thm_GlobalTheory_CuspRep_unip_add
import Theorems.hex_3f.hex_96.Thm_GlobalTheory_T_exists_conj_finiteUnipotent_mem_openSubgroup
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_25.hex_2c.Thm_GroundTheory_Automorphic_AutomorphicForm_one_le_height
import Theorems.hex_9b.hex_3c.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archConv_apply
import Theorems.hex_27.hex_ab.Thm_GroundTheory_Automorphic_CuspidalSpectrum_exists_norm_archMat_conj_le
import Theorems.hex_52.hex_d1.Thm_GroundTheory_Automorphic_CuspidalSpectrum_finAvg_apply
import Theorems.hex_83.hex_2d.Thm_GroundTheory_Automorphic_CuspidalSpectrum_map_altPoint
import Theorems.hex_1a.hex_7d.Thm_GroundTheory_Automorphic_CuspidalSpectrum_truncInfHom_apply
import Theorems.hex_a0.hex_31.Thm_GroundTheory_Automorphic_CuspidalSpectrum_truncInf_add_truncFin
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_52.hex_ca.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightTranslateEnd
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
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
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_72.hex_ec.Thm_GroundTheory_Automorphic_UnitaryRep_directSum_apply
import Theorems.hex_37.hex_7b.Thm_GroundTheory_Automorphic_altSum_zero
import Theorems.hex_ad.hex_41.Thm_GroundTheory_Automorphic_coe_diagConj
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_e5.hex_41.Thm_GroundTheory_Automorphic_diagUnipotentHomeomorph_apply
import Theorems.hex_ef.hex_8a.Thm_GroundTheory_Automorphic_exists_finite_altPoint_eq_natCast_mul
import Theorems.hex_e1.hex_f7.Thm_GroundTheory_Automorphic_infinite_mem_scaledInfSet
import Theorems.hex_5b.hex_c0.Thm_GroundTheory_Automorphic_isCompact_scaledInfSet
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
import Theorems.hex_10.hex_f2.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_07c502f74a67
import Theorems.hex_2f.hex_f6.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_8b9feb6314fb
import Theorems.hex_22.hex_07.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
import Theorems.hex_44.hex_1d.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
import Theorems.hex_4f.hex_fd.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
import Theorems.hex_59.hex_ff.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a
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
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.archConv_apply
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
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_07c502f74a67
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_8b9feb6314fb
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a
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
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv



set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology GroundTheory.Automorphic.Reduction
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.HCF GlobalTheory.HCF.Decay
namespace GlobalTheory.HCF.Decay
theorem _root_.solution (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (L : Subgroup (GL (Fin a) (Af E)))
    (hL : IsOpen (L : Set (GL (Fin a) (Af E)))) (W : Submodule ℂ (Kinf E a → ℂ)) (X : Set (Module.End ℂ (Sm E a) → ℂ))
    (N : ℕ) (β : Lie E a → ℂ) (hβ : ContDiff ℝ ∞ β) (hβc : HasCompactSupport β) (hβu : tsupport β ⊆ invSet E a)
    (hrep : ∀ φ ∈ formsGL E a L W X N, ∀ g : GA E a, ∫ x, chart φ.1 g x * β x = φ.1 g)
    (φ : Sm E a) (hφ : φ ∈ Submodule.span ℂ (formsGL E a L W X N)) (hcusp : IsCuspidal φ.1)
    (Ω : Set (GA E a)) (hΩ : IsCompact Ω) (hΩB : Ω ⊆ ((adelicBorel : Subgroup (GA E a)) : Set (GA E a)))
    (t C₀ : ℝ) (N₀ : ℕ) (ht : 0 < t)
    (hgrow : ∀ b ∈ Ω, ∀ (r : Fin a → ℝ) (hr : ∀ i, 0 < r i), ∀ k ∈ (maxCompact : Subgroup (GA E a)),
      ∀ y : GL (Fin a) (Cinf E), ‖φ.1 (b * diagUnits a (fun i => posIdele (K := E) (r i) (hr i)) * k * infGL E a y)‖ ≤
        C₀ * (∑ i, (r i + (r i)⁻¹)) ^ N₀ * GlobalTheory.CuspRep.height y ^ N₀)
    (m s : ℕ) (hs : 0 < s) (hsa : s < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b ∈ Ω, ∀ (r : Fin a → ℝ) (hr : ∀ i, 0 < r i), (∀ i j : Fin a, (j : ℕ) = i + 1 → t * r j ≤ r i) →
      ∀ k ∈ (maxCompact : Subgroup (GA E a)),
      ‖φ.1 (b * diagUnits a (fun i => posIdele (K := E) (r i) (hr i)) * k)‖ ≤
        C * (r ⟨s, hsa⟩ / r ⟨s - 1, by omega⟩) ^ m * (∑ i, (r i + (r i)⁻¹)) ^ N₀ := by
  classical
  obtain ⟨M, hM, hfin⟩ := GlobalTheory.T.exists_conj_finiteUnipotent_mem_openSubgroup E a s L hL Ω hΩ
  obtain ⟨C₁, hC₁⟩ := GroundTheory.Automorphic.CuspidalSpectrum.exists_norm_archMat_conj_le hΩ hΩB ht hs hsa
    (GroundTheory.Automorphic.isCompact_scaledInfSet (K := E) M)
  obtain ⟨cT, hcT0, hcT⟩ := normTransfer E a
  set K₁ := cT * max C₁ 0 with hK₁
  have hK₁0 : 0 ≤ K₁ := mul_nonneg hcT0 (le_max_right _ _)
  obtain ⟨c, Q, hc0, hQ, hQinv, hdiff⟩ := diffInt E a β hβ hβc hβu m (K₁ * t⁻¹)
  obtain ⟨H, hH⟩ := heightBound E a Q hQ hQinv
  set H' := max H 1 with hH'
  set C₀' := max C₀ 0 with hC₀'
  have hH'0 : 0 ≤ H' := le_trans zero_le_one (le_max_right _ _)
  have hC₀'0 : 0 ≤ C₀' := le_max_right _ _
  refine ⟨c * C₀' * H' ^ N₀ * K₁ ^ m, by positivity, ?_⟩
  intro b hb r hr hsieg k hk
  set x := b * diagUnits a (fun i => posIdele (K := E) (r i) (hr i)) * k with hx
  set Sr := ∑ i, (r i + (r i)⁻¹) with hSr
  have hSr0 : 0 ≤ Sr := Finset.sum_nonneg fun i _ => add_nonneg (hr i).le (inv_nonneg.2 (hr i).le)
  set gain := r ⟨s, hsa⟩ / r ⟨s - 1, by omega⟩ with hgaindef
  have hgain0 : 0 ≤ gain := div_nonneg (hr _).le (hr _).le
  have hgain : gain ≤ t⁻¹ := by
    have h1 := hsieg ⟨s - 1, by omega⟩ ⟨s, hsa⟩ (by simp; omega)
    rw [hgaindef, div_le_iff₀ (hr _), ← div_eq_inv_mul, le_div_iff₀ ht, mul_comm]
    exact h1
  set f := chart φ.1 x with hf
  have hfc : ContinuousOn f (invSet E a) := (φ.2 x).continuousOn
  set F := C₀' * Sr ^ N₀ * H' ^ N₀ with hF
  have hF0 : 0 ≤ F := by positivity
  have hfQ : ∀ w ∈ Q, ‖f w‖ ≤ F := by
    intro w hw
    obtain ⟨u, hu⟩ := hQinv hw
    have hw' : w = toL u.val := by rw [hu]; rfl
    rw [hw'] at hw ⊢
    rw [hf, chart_val]
    have h1 := hgrow b hb r hr k hk u
    have h2 : GlobalTheory.CuspRep.height u ^ N₀ ≤ H' ^ N₀ :=
      pow_le_pow_left₀ (le_trans zero_le_one (one_le_height u)) ((hH u hw).trans (le_max_left _ _)) _
    calc ‖φ.1 (x * infGL E a u)‖ ≤ C₀ * Sr ^ N₀ * GlobalTheory.CuspRep.height u ^ N₀ := h1
      _ ≤ C₀' * Sr ^ N₀ * GlobalTheory.CuspRep.height u ^ N₀ := by
          gcongr
          · exact pow_nonneg (le_trans zero_le_one (one_le_height u)) _
          · exact le_max_left _ _
      _ ≤ F := by rw [hF]; gcongr
  refine meanIter E a s hs hsa φ.1 (span_left hφ) hcusp (span_cont hL hφ) M hM x m _ ?_
  intro y hy
  set Yv : Fin m → Matrix (Fin a) (Fin a) (Cinf E) := fun i => conjY E x (y i) with hYv
  have hYY : ∀ i j, Yv i * Yv j = 0 := fun i j => conjY_mul x _ _
  have hYn : ∀ i, ‖toL (Yv i)‖ ≤ K₁ * gain := by
    intro i
    have h1 := hC₁ b hb r hr hsieg k hk (GroundTheory.Automorphic.CuspidalSpectrum.truncInf (y i)) (fun p => rfl)
      (fun p => GroundTheory.Automorphic.infinite_mem_scaledInfSet hM (hy i) p)
    have h2 := hcT (((x⁻¹ : GA E a) : Matrix (Fin a) (Fin a) (Ad E)) *
      nilM (GroundTheory.Automorphic.CuspidalSpectrum.truncInf (y i)) * (x : Matrix (Fin a) (Fin a) (Ad E)))
    have e : Yv i = (((x⁻¹ : GA E a) : Matrix (Fin a) (Fin a) (Ad E)) *
        nilM (GroundTheory.Automorphic.CuspidalSpectrum.truncInf (y i)) * (x : Matrix (Fin a) (Fin a) (Ad E))).map (pInf E) := by
      rw [hYv]; dsimp only; rw [← conjY_truncInf, conjY_apply]
    rw [e]
    refine h2.trans ?_
    calc cT * ‖GroundTheory.Automorphic.CuspidalSpectrum.archMat E a (((x⁻¹ : GA E a) : Matrix (Fin a) (Fin a) (Ad E)) *
          nilM (GroundTheory.Automorphic.CuspidalSpectrum.truncInf (y i)) * (x : Matrix (Fin a) (Fin a) (Ad E)))‖
        ≤ cT * (C₁ * gain) := mul_le_mul_of_nonneg_left h1 hcT0
      _ ≤ cT * (max C₁ 0 * gain) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _) hgain0) hcT0
      _ = K₁ * gain := by rw [hK₁]; ring
  have hYR : ∀ i, ‖toL (Yv i)‖ ≤ K₁ * t⁻¹ := fun i => (hYn i).trans (mul_le_mul_of_nonneg_left hgain hK₁0)
  have key : ∀ ε : Fin m → Bool, φ.1 (unip (GroundTheory.Automorphic.altPoint y ε) * x) =
      ∫ w, f (toL ((1 + GroundTheory.Automorphic.altPoint Yv ε) * Matrix.of w)) * β w := by
    intro ε
    set sε := GroundTheory.Automorphic.altPoint y ε with hsε
    have hsplit : unip sε * x = x * (x⁻¹ * unip (GroundTheory.Automorphic.CuspidalSpectrum.truncInf sε) * x) *
        (x⁻¹ * unip (GroundTheory.Automorphic.CuspidalSpectrum.truncFin sε) * x) := by
      conv_lhs => rw [← GroundTheory.Automorphic.CuspidalSpectrum.truncInf_add_truncFin sε, unip_add]
      group
    obtain ⟨l, hl, hle⟩ := hfin b hb r hr k hk (GroundTheory.Automorphic.CuspidalSpectrum.truncFin sε) (fun p => rfl)
      (fun p => GroundTheory.Automorphic.exists_finite_altPoint_eq_natCast_mul hM y hy ε p)
    rw [hsplit, hle, span_right hφ hl, conj_unip_eq x _ (fun p => rfl)]
    rw [← reproSpan E a L W X N β hβ hβc hβu hrep φ hφ, chart_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    have hv := val_map_conj_unip x (GroundTheory.Automorphic.CuspidalSpectrum.truncInf sε)
    rw [conjY_truncInf, hsε, GroundTheory.Automorphic.CuspidalSpectrum.map_altPoint] at hv
    simp only [Function.comp_apply]
    congr 2
    change toL (((Matrix.GeneralLinearGroup.map (pInf E) _ : GL (Fin a) (Cinf E)) : Matrix (Fin a) (Fin a) (Cinf E)) * Matrix.of w) = _
    rw [hv]
  have hsum : ∑ ε : Fin m → Bool, (GroundTheory.Automorphic.altSign ε : ℂ) * φ.1 (unip (GroundTheory.Automorphic.altPoint y ε) * x) =
      ∑ ε : Fin m → Bool, (GroundTheory.Automorphic.altSign ε : ℂ) *
        ∫ w, f (toL ((1 + GroundTheory.Automorphic.altPoint Yv ε) * Matrix.of w)) * β w :=
    Finset.sum_congr rfl fun ε _ => by rw [key ε]
  rw [hsum]
  refine (hdiff f hfc F hF0 hfQ Yv hYY hYR).trans ?_
  have hprod : ∏ i, ‖toL (Yv i)‖ ≤ (K₁ * gain) ^ m := by
    rw [← Fin.prod_const]
    exact Finset.prod_le_prod (fun i _ => norm_nonneg _) fun i _ => hYn i
  calc c * F * ∏ i, ‖toL (Yv i)‖ ≤ c * F * (K₁ * gain) ^ m := mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = c * C₀' * H' ^ N₀ * K₁ ^ m * gain ^ m * Sr ^ N₀ := by rw [hF]; ring
end GlobalTheory.HCF.Decay
