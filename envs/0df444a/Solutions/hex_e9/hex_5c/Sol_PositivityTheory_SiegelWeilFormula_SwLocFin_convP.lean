-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.SwLocFin.convP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:56:21.830375+00:00
-- url     : https://prove2.me/submissions/2298e5ff-ff26-4c42-a267-ad5672ce0320

import Definitions.hex_6a.hex_c3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ContinuousLatticeNorm
import Definitions.hex_6a.hex_ad.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ExistsLatticeNormGePow
import Theorems.hex_c3.hex_57.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_LatticeCovolumeGrowth_exists_lattice_norm_ge_pow
import Theorems.hex_08.hex_95.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_LatticeCovolumeGrowth_scH_val
import Theorems.hex_3a.hex_3c.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_LatticeCovolumeGrowth_exists_scale
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_4e.hex_8a.Thm_GlobalTheory_Cont_CoeffAt_const_mul
import Theorems.hex_bc.hex_a4.Thm_GlobalTheory_Cont_ValueAt_const_mul
import Theorems.hex_9c.hex_a8.Thm_GlobalTheory_Cont_coeffAt_zero
import Theorems.hex_a0.hex_75.Thm_GlobalTheory_CuspDecay_measure_lt_top
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_ac.hex_95.Thm_GlobalTheory_MixModel_adj_add
import Theorems.hex_1d.hex_dc.Thm_GlobalTheory_MixModel_adj_adj
import Theorems.hex_5d.hex_53.Thm_GlobalTheory_MixModel_adj_gA
import Theorems.hex_e9.hex_bf.Thm_GlobalTheory_MixModel_adj_giA
import Theorems.hex_b8.hex_de.Thm_GlobalTheory_MixModel_adj_mul
import Theorems.hex_40.hex_21.Thm_GlobalTheory_MixModel_adj_neg
import Theorems.hex_53.hex_12.Thm_GlobalTheory_MixModel_adj_one
import Theorems.hex_1a.hex_7c.Thm_GlobalTheory_MixModel_adj_smul
import Theorems.hex_0a.hex_81.Thm_GlobalTheory_MixModel_adj_sub
import Theorems.hex_e5.hex_6f.Thm_GlobalTheory_MixModel_adj_zero
import Theorems.hex_e2.hex_a5.Thm_GlobalTheory_MixModel_cA_half
import Theorems.hex_12.hex_a4.Thm_GlobalTheory_MixModel_gA_giA_cancel
import Theorems.hex_c9.hex_88.Thm_GlobalTheory_MixModel_gA_mul_giA
import Theorems.hex_28.hex_a9.Thm_GlobalTheory_MixModel_giA_gA_cancel
import Theorems.hex_dc.hex_7f.Thm_GlobalTheory_MixModel_mt_ofMat
import Theorems.hex_ff.hex_02.Thm_GlobalTheory_MixModel_mt_one
import Theorems.hex_b0.hex_59.Thm_GlobalTheory_MixModel_rat_add
import Theorems.hex_94.hex_98.Thm_GlobalTheory_MixModel_rat_neg
import Theorems.hex_cb.hex_7b.Thm_GlobalTheory_MixModel_rat_smul
import Theorems.hex_8d.hex_04.Thm_GlobalTheory_MixModel_rat_sub
import Theorems.hex_41.hex_af.Thm_GlobalTheory_MixModel_rat_zero
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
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
import Theorems.hex_77.hex_d6.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_continuous_lattice_norm
import Theorems.hex_2c.hex_c4.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_continuous_nM
import Theorems.hex_3b.hex_2b.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_continuous_uu
import Theorems.hex_20.hex_99.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_exists_norm_lt_one
import Theorems.hex_b0.hex_f7.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_isCompact_ballH
import Theorems.hex_bf.hex_04.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_lattice_norm_ge_one
import Theorems.hex_b8.hex_62.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_measurableSet_ballH
import Theorems.hex_a5.hex_19.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_nM_smul
import Theorems.hex_02.hex_0b.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_uu_bound
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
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
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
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
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Cont.coeffAt_zero
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAtInf
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAt_self
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAt
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAtInf_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LFun.val_inv
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.MixModel.adj_add
attribute [local simp] GlobalTheory.MixModel.adj_adj
attribute [local simp] GlobalTheory.MixModel.adj_gA
attribute [local simp] GlobalTheory.MixModel.adj_giA
attribute [local simp] GlobalTheory.MixModel.adj_mul
attribute [local simp] GlobalTheory.MixModel.adj_neg
attribute [local simp] GlobalTheory.MixModel.adj_one
attribute [local simp] GlobalTheory.MixModel.adj_smul
attribute [local simp] GlobalTheory.MixModel.adj_sub
attribute [local simp] GlobalTheory.MixModel.adj_zero
attribute [local simp] GlobalTheory.MixModel.cA_half
attribute [local simp] GlobalTheory.MixModel.gA_giA_cancel
attribute [local simp] GlobalTheory.MixModel.gA_mul_giA
attribute [local simp] GlobalTheory.MixModel.giA_gA_cancel
attribute [local simp] GlobalTheory.MixModel.mt_ofMat
attribute [local simp] GlobalTheory.MixModel.mt_one
attribute [local simp] GlobalTheory.MixModel.rat_add
attribute [local simp] GlobalTheory.MixModel.rat_neg
attribute [local simp] GlobalTheory.MixModel.rat_smul
attribute [local simp] GlobalTheory.MixModel.rat_sub
attribute [local simp] GlobalTheory.MixModel.rat_zero
attribute [local simp] GlobalTheory.RestrMeas.normHaar_self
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.SwLocFin
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter Topology
open PositivityTheory.SiegelWeilFormula.SwLocFin.LatticeCovolumeGrowth
open scoped TensorProduct Matrix ENNReal NNReal
namespace PositivityTheory.SiegelWeilFormula.SwLocFin
theorem _root_.solution : ConvP := by
  intro F E _ _ _ _ _ σ M J n ψ v μv νv lam L₁ L₂ Φv g T h
  haveI : lam.IsAddHaarMeasure := h.haar
  haveI : νv.IsAddHaarMeasure := h.sdH.1
  obtain ⟨ϖ, hϖ0, hϖ1⟩ := exists_norm_lt_one (F := F) v
  have hϖne : ϖ ≠ 0 := norm_pos_iff.1 hϖ0
  obtain ⟨R₀, hR₀, hKL⟩ := exists_lattice_norm_ge_pow hϖ0 hϖ1 lam h.co₁ h.co₂
  obtain ⟨k, hk⟩ := exists_scale σ n νv hϖne
  obtain ⟨C, hC⟩ := uu_bound h
  have hnu1 := lattice_norm_ge_one h
  set q : ℝ := ‖ϖ‖⁻¹ with hq
  have hq1 : 1 < q := (one_lt_inv₀ hϖ0).2 hϖ1
  set V := νv {b : HermR (Fv F v) σ n | nM v b.1 ≤ R₀} with hVdef
  have hV : V ≠ ⊤ := (isCompact_ballH R₀).measure_lt_top.ne
  have hstep : ∀ r : ℝ, νv {b : HermR (Fv F v) σ n | nM v b.1 ≤ r * q} =
      k * νv {b : HermR (Fv F v) σ n | nM v b.1 ≤ r} := by
    intro r
    rw [← hk _ (measurableSet_ballH r)]
    refine congrArg νv (Set.ext fun b => ?_)
    show nM v b.1 ≤ r * q ↔ nM v (scH σ n hϖne b).1 ≤ r
    have hs : nM v (scH σ n hϖne b).1 = ‖ϖ‖ * nM v b.1 := by
      rw [scH_val]; exact nM_smul ϖ b.1
    rw [hs, hq, ← div_eq_mul_inv, le_div_iff₀ hϖ0, mul_comm]
  have hball : ∀ j : ℕ, νv {b : HermR (Fv F v) σ n | nM v b.1 ≤ R₀ * q ^ j} = (k : ℝ≥0∞) ^ j * V := by
    intro j
    induction j with
    | zero => simp only [pow_zero, mul_one, one_mul]; exact hVdef.symm
    | succ j ih => rw [pow_succ, ← mul_assoc, hstep, ih, pow_succ]; ring
  set σs : ℝ := Real.logb 2 (2 * k + 2) with hσs
  have hσs0 : 0 ≤ σs := Real.logb_nonneg one_lt_two (by linarith [NNReal.coe_nonneg k])
  refine ⟨((M : ℝ) - n) / 2 + σs, fun z hz => ?_⟩
  set s : ℝ := z.re - ((M : ℝ) - n) / 2 with hs
  have hsσ : σs < s := by rw [hs]; linarith
  have hs0 : 0 ≤ s := by linarith
  have h2s : 2 * (k : ℝ) + 2 ≤ 2 ^ s := by
    calc 2 * (k : ℝ) + 2 = 2 ^ σs := (Real.rpow_logb two_pos (by norm_num) (by positivity)).symm
      _ ≤ 2 ^ s := Real.rpow_le_rpow_of_exponent_le one_le_two hsσ.le
  set r : ℝ := (2 : ℝ) ^ (-s) with hrdef
  have hr0 : 0 ≤ r := by positivity
  have hrk : r * k < 1 := by
    have h2pos : 0 < (2 : ℝ) ^ s := by positivity
    rw [hrdef, Real.rpow_neg zero_le_two, inv_mul_eq_div, div_lt_one h2pos]
    linarith [NNReal.coe_nonneg k]
  set H : HermR (Fv F v) σ n → ℝ := fun b => nu2 lam L₁ L₂ b.1 ^ (-s) with hH
  have hHc : Continuous H := (continuous_lattice_norm h).rpow_const fun b => Or.inl (by linarith [hnu1 b])
  have hH0 : ∀ b, 0 ≤ H b := fun b => Real.rpow_nonneg (by linarith [hnu1 b]) _
  have hH1 : ∀ b, H b ≤ 1 := fun b => Real.rpow_le_one_of_one_le_of_nonpos (hnu1 b) (by linarith)
  set A : ℕ → Set (HermR (Fv F v) σ n) :=
    fun j => {b | R₀ * q ^ j ≤ nM v b.1 ∧ nM v b.1 ≤ R₀ * q ^ (j + 1)} with hA
  have hm : Measurable fun b : HermR (Fv F v) σ n => nM v b.1 :=
    (show Continuous fun b : HermR (Fv F v) σ n => nM v b.1 from continuous_nM.comp continuous_subtype_val).measurable
  have hAm : ∀ j, MeasurableSet (A j) := fun j =>
    (measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const)
  have hHA : ∀ j, ∀ b ∈ A j, H b ≤ r ^ j := by
    intro j b hb
    have h2 : (2 : ℝ) ^ j ≤ nu2 lam L₁ L₂ b.1 := hKL j b.1 (hnu1 b) hb.1
    calc H b ≤ ((2 : ℝ) ^ j) ^ (-s) := Real.rpow_le_rpow_of_nonpos (by positivity) h2 (by linarith)
      _ = r ^ j := by
        rw [hrdef, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
          ← Real.rpow_mul zero_le_two, mul_comm]
  have hcov : (Set.univ : Set (HermR (Fv F v) σ n)) ⊆ {b | nM v b.1 ≤ R₀} ∪ ⋃ j, A j := by
    intro b _
    by_cases hb : nM v b.1 ≤ R₀
    · exact Or.inl hb
    · push_neg at hb
      obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near (x := nM v b.1 / R₀) (y := q) ((one_le_div hR₀).2 hb.le) hq1
      refine Or.inr (Set.mem_iUnion.2 ⟨j, ?_, ?_⟩)
      · rw [mul_comm]; exact (le_div_iff₀ hR₀).1 hj1
      · rw [mul_comm]; exact ((div_lt_iff₀ hR₀).1 hj2).le
  have hBint : ∫⁻ b in {b : HermR (Fv F v) σ n | nM v b.1 ≤ R₀}, ENNReal.ofReal (H b) ∂νv ≤ V := by
    calc _ ≤ ∫⁻ _ in {b : HermR (Fv F v) σ n | nM v b.1 ≤ R₀}, 1 ∂νv :=
          lintegral_mono fun b => ENNReal.ofReal_le_one.2 (hH1 b)
      _ = V := by rw [setLIntegral_const, one_mul]
  have hAint : ∀ j, ∫⁻ b in A j, ENNReal.ofReal (H b) ∂νv ≤ (k : ℝ≥0∞) * V * ENNReal.ofReal (r * k) ^ j := by
    intro j
    calc ∫⁻ b in A j, ENNReal.ofReal (H b) ∂νv ≤ ∫⁻ _ in A j, ENNReal.ofReal (r ^ j) ∂νv :=
          lintegral_mono_ae (ae_restrict_of_forall_mem (hAm j) fun b hb => ENNReal.ofReal_le_ofReal (hHA j b hb))
      _ = ENNReal.ofReal (r ^ j) * νv (A j) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (r ^ j) * ((k : ℝ≥0∞) ^ (j + 1) * V) := by
          gcongr
          rw [← hball (j + 1)]
          exact measure_mono fun b hb => hb.2
      _ = (k : ℝ≥0∞) * V * ENNReal.ofReal (r * k) ^ j := by
          rw [ENNReal.ofReal_pow hr0, ENNReal.ofReal_mul hr0, ENNReal.ofReal_coe_nnreal]; ring
  have hx : ENNReal.ofReal (r * k) < 1 := by rw [ENNReal.ofReal_lt_one]; exact hrk
  have hHint : Integrable H νv := by
    refine ⟨hHc.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hH0)]
    calc ∫⁻ b, ENNReal.ofReal (H b) ∂νv = ∫⁻ b in Set.univ, ENNReal.ofReal (H b) ∂νv := by rw [Measure.restrict_univ]
      _ ≤ ∫⁻ b in {b | nM v b.1 ≤ R₀} ∪ ⋃ j, A j, ENNReal.ofReal (H b) ∂νv := lintegral_mono_set hcov
      _ ≤ ∫⁻ b in {b : HermR (Fv F v) σ n | nM v b.1 ≤ R₀}, ENNReal.ofReal (H b) ∂νv +
            ∫⁻ b in ⋃ j, A j, ENNReal.ofReal (H b) ∂νv := lintegral_union_le _ _ _
      _ ≤ ∫⁻ b in {b : HermR (Fv F v) σ n | nM v b.1 ≤ R₀}, ENNReal.ofReal (H b) ∂νv +
            ∑' j, ∫⁻ b in A j, ENNReal.ofReal (H b) ∂νv := add_le_add le_rfl (lintegral_iUnion_le _ _)
      _ ≤ V + ∑' j, (k : ℝ≥0∞) * V * ENNReal.ofReal (r * k) ^ j := add_le_add hBint (ENNReal.tsum_le_tsum hAint)
      _ = V + (k : ℝ≥0∞) * V * (1 - ENNReal.ofReal (r * k))⁻¹ := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      _ < ⊤ := ENNReal.add_lt_top.2 ⟨hV.lt_top, ENNReal.mul_lt_top
          (ENNReal.mul_lt_top ENNReal.coe_lt_top hV.lt_top) (ENNReal.inv_lt_top.2 (tsub_pos_iff_lt.2 hx))⟩
  have hf : whI (Fv F v) σ J (psiV F ψ v) μv Φv (nu2 lam L₁ L₂) T.1 z =
      fun b => ((nu2 lam L₁ L₂ b.1 : ℝ) : ℂ) ^ (-(z - ((M : ℂ) - n) / 2)) * uu σ J ψ v μv Φv T b := by
    funext b; simp only [whI, uu, mul_assoc]
  rw [hf]
  refine (hHint.const_mul C).mono' ?_ (Eventually.of_forall fun b => ?_)
  · exact (((Complex.continuous_ofReal.comp (continuous_lattice_norm h)).cpow continuous_const fun b =>
      Complex.ofReal_mem_slitPlane.2 (by linarith [hnu1 b])).mul (continuous_uu h)).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [hnu1 b])]
    have hre : (-(z - ((M : ℂ) - n) / 2)).re = -s := by
      rw [hs]; simp [Complex.sub_re, Complex.div_ofNat_re]
    rw [hre, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC b) (hH0 b)
end PositivityTheory.SiegelWeilFormula.SwLocFin
