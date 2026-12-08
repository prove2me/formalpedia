-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.gLsing_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T01:27:27.065792+00:00
-- url     : https://prove2.me/submissions/6f7942f7-feb2-4f3e-a5d8-aa82042ff7c7

import Definitions.hex_08.hex_81.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_HermCocompact
import Definitions.hex_8b.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PoissonSummationHermitianLattice
import Definitions.hex_00.hex_ed.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_FdSetIntegralCharEqZero
import Definitions.hex_3e.hex_c7.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LamSing
import Theorems.hex_12.hex_cb.Thm_PositivityTheory_Rg_Sw_Glob_LamSingH_JJ_sq
import Theorems.hex_2b.hex_83.Thm_PositivityTheory_Rg_Sw_Glob_LamSingH_mR_toGR
import Theorems.hex_38.hex_bc.Thm_PositivityTheory_Rg_Sw_Glob_LamSingH_toGR_mR
import Theorems.hex_d9.hex_e0.Thm_PositivityTheory_Rg_Sw_Glob_LamSingH_mR_mul
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_5b.hex_55.Thm_Formalism_IndefR_Tow_fd_setIntegral_add
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_b7.hex_3f.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_left
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_91.hex_52.Thm_GlobalTheory_BesselChar_StrictUp_mul_left
import Theorems.hex_91.hex_a0.Thm_GlobalTheory_BesselChar_Unip_mul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_5f.hex_a9.Thm_GlobalTheory_CompanionTheory_FourierComplete_countable_numberField
import Theorems.hex_4e.hex_8a.Thm_GlobalTheory_Cont_CoeffAt_const_mul
import Theorems.hex_ef.hex_1f.Thm_GlobalTheory_Cont_IsExtAt_eventually
import Theorems.hex_bc.hex_a4.Thm_GlobalTheory_Cont_ValueAt_const_mul
import Theorems.hex_9c.hex_a8.Thm_GlobalTheory_Cont_coeffAt_zero
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_9b.hex_6f.Thm_GlobalTheory_Grow_ModGrowthExp_mul
import Theorems.hex_f4.hex_c0.Thm_GlobalTheory_Grow_ModGrowth_mul
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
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
import Theorems.hex_b9.hex_c3.Thm_GlobalTheory_MixModel_lattice_Mx
import Theorems.hex_a7.hex_42.Thm_GlobalTheory_MixModel_mem_ratMx
import Theorems.hex_dc.hex_7f.Thm_GlobalTheory_MixModel_mt_ofMat
import Theorems.hex_ff.hex_02.Thm_GlobalTheory_MixModel_mt_one
import Theorems.hex_b0.hex_59.Thm_GlobalTheory_MixModel_rat_add
import Theorems.hex_94.hex_98.Thm_GlobalTheory_MixModel_rat_neg
import Theorems.hex_cb.hex_7b.Thm_GlobalTheory_MixModel_rat_smul
import Theorems.hex_8d.hex_04.Thm_GlobalTheory_MixModel_rat_sub
import Theorems.hex_41.hex_af.Thm_GlobalTheory_MixModel_rat_zero
import Theorems.hex_37.hex_7c.Thm_GlobalTheory_OpTrace_trace_add
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_ae.hex_b8.Thm_GlobalTheory_SplitWeil_t2Space
import Theorems.hex_91.hex_74.Thm_GroundTheory_Global_coe_circleToUnits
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
import Theorems.hex_f1.hex_54.Thm_PI_VolStabS_HasDens_const_mul
import Theorems.hex_a4.hex_0e.Thm_PI_VolStabS_HasDens_le
import Theorems.hex_42.hex_c7.Thm_PI_VolStabS_countable_numberField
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
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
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
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg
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
attribute [local simp] GlobalTheory.CuspRep.lie_apply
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
attribute [local simp] GroundTheory.Global.coe_circleToUnits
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
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv



set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
open GlobalTheory.CompanionTheory.HermPoisson
variable {D : D7} {n : ℕ}
open LamSingH
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000
namespace PositivityTheory.Rg.Sw.Glob
theorem _root_.solution (hFZ : FourierZeroN) (hTS : TwoSided) (hD : DenseTau) (hCD : PositivityTheory.PfSWUS.CoefDataExists)
    (hNb : NbFacts) (hCh : CharFacts) (hCo : HermCocompact) (hSp : SplitTauP) (hNt : NbTauP) (hPer : ChiPer) :
    GLsing := by
  classical
  intro D n ψ θ τ ι hψ hθ hι F hFc hF hΛ ψ₀ hψ₀ nb' hnb' g a b
  obtain ⟨nb, lam, 𝓖, hcd⟩ := hCD D n
  obtain ⟨hnb, hlam, hfd, hvol⟩ := hcd
  obtain ⟨hcont, hadd, hrat⟩ := hNb D n nb hnb
  obtain ⟨hbx0, hchar⟩ := hNt D n ψ θ τ ι hψ hθ hι nb hnb nb' hnb'
  choose bx hbx using hbx0
  obtain ⟨K, hK, hKc⟩ := hCo D n
  obtain ⟨hψ₀c, hψ₀s, hψ₀F⟩ := hψ₀
  obtain ⟨i1, i2, i3, i4, -, -⟩ := lattice_Mx D n n
  haveI : IsTopologicalAddGroup (Mx D n n) := i1
  haveI : LocallyCompactSpace (Mx D n n) := i2
  haveI : SecondCountableTopology (Mx D n n) := i3
  haveI : T2Space (Mx D n n) := i4
  haveI : SecondCountableTopology (hermA D n) := Topology.IsInducing.subtypeVal.secondCountableTopology
  haveI : T2Space (hermA D n) := Topology.IsEmbedding.subtypeVal.t2Space
  haveI : BorelSpace (Mx D n n) := ⟨rfl⟩
  haveI : Countable D.host.E := GlobalTheory.CompanionTheory.FourierComplete.countable_numberField D.host.E
  haveI : Countable (Matrix (Fin n) (Fin n) D.host.E) :=
    inferInstanceAs (Countable (Fin n → Fin n → D.host.E))
  have hmem : ∀ q : ratHerm D n, q.1.1 ∈ ratMx D n n := fun q => AddSubgroup.mem_comap.1 q.2
  haveI : Countable (ratHerm D n) := by
    choose g hg using fun q : ratHerm D n => mem_ratMx.1 (hmem q)
    exact Function.Injective.countable (f := g) fun a b h =>
      Subtype.ext (Subtype.ext (by rw [← hg a, ← hg b, h]))
  haveI := hlam
  have hιc : Continuous ι := hι.1

  have hnb'c : Continuous nb' := by
    have hv : Continuous fun x => ((nb' x : GL (Fin n ⊕ Fin n) ℂ) : M2 n) := by
      have e : (fun x => ((nb' x : GL (Fin n ⊕ Fin n) ℂ) : M2 n)) = fun x => nU (herm x) := funext hnb'
      rw [e]
      refine Continuous.matrix_fromBlocks continuous_const ?_ continuous_const continuous_const
      refine continuous_pi fun i => continuous_pi fun j => ?_
      simp only [herm]
      fun_prop
    have hinv : ∀ x, (((nb' x : GL (Fin n ⊕ Fin n) ℂ)⁻¹ : GL (Fin n ⊕ Fin n) ℂ) : M2 n) = nU (-herm x) := by
      intro x
      apply Units.inv_eq_of_mul_eq_one_right
      change mR (nb' x) * nU (-herm x) = 1
      rw [hnb' x, nU, nU, Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, Matrix.one_mul, Matrix.zero_mul, zero_add, Matrix.mul_neg,
        add_neg_cancel, neg_add_cancel, neg_zero]
      exact (Matrix.fromBlocks_one : Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) 0 0 1 = (1 : M2 n))
    have hi : Continuous fun x => (((nb' x : GL (Fin n ⊕ Fin n) ℂ)⁻¹ : GL (Fin n ⊕ Fin n) ℂ) : M2 n) := by
      rw [funext hinv]
      refine Continuous.matrix_fromBlocks continuous_const ?_ continuous_const continuous_const
      refine continuous_pi fun i => continuous_pi fun j => ?_
      simp only [herm, Pi.neg_apply, Matrix.neg_apply]
      fun_prop
    exact Continuous.subtype_mk (Units.continuous_iff.2 ⟨hv, hi⟩) _
  have hcomm : ∀ x c, ι (nb' x) * nb c = nb c * ι (nb' x) := by
    intro x c
    rw [hbx x, ← hadd, ← hadd, add_comm]
  have hper : ∀ (g' : G D n) (c : hermA D n), ∃ k ∈ K, F (nb c * g') = F (nb k * g') := by
    intro g' c
    obtain ⟨l, hl, hcl⟩ := hKc c
    refine ⟨c - l, hcl, ?_⟩
    have e : nb c = nb l * nb (c - l) := by rw [← hadd, add_sub_cancel]
    rw [e, mul_assoc, hF _ (hrat l hl)]

  have hA : ∀ g' : G D n, ∫ x, F (ι (nb' x) * g') * ψ₀ x = 0 := by
    set h : G D n → ℂ := fun g' => ∫ x, F (ι (nb' x) * g') * ψ₀ x with hdef
    have hΦc : Continuous fun z : G D n × (Fin n → Fin n → ℝ) => F (ι (nb' z.2) * z.1) :=
      hFc.comp ((hιc.comp (hnb'c.comp continuous_snd)).mul continuous_fst)
    have hint : ∀ g', Integrable (fun x => F (ι (nb' x) * g') * ψ₀ x) := fun g' =>
      (((hFc.comp ((hιc.comp hnb'c).mul continuous_const))).mul hψ₀c).integrable_of_hasCompactSupport
        (hψ₀s.mul_left)
    have hhc : Continuous h := by
      rw [continuous_iff_continuousAt]
      intro g0
      rw [Metric.continuousAt_iff']
      intro ε hε
      set c1 : ℝ := ∫ x, ‖ψ₀ x‖ with hc1
      have h0 : 0 ≤ c1 := integral_nonneg fun x => norm_nonneg _
      set c0 : ℝ := c1 + 1 with hc0
      have hc0p : 0 < c0 := by linarith
      set δ := ε / c0
      have hδ : 0 < δ := div_pos hε hc0p
      have hev : ∀ᶠ g' in nhds g0, ∀ x ∈ tsupport ψ₀, ‖F (ι (nb' x) * g') - F (ι (nb' x) * g0)‖ < δ := by
        refine hψ₀s.isCompact.eventually_forall_of_forall_eventually fun x _ => ?_
        have h1 := (hΦc.tendsto (g0, x)).eventually (Metric.ball_mem_nhds _ (half_pos hδ))
        have h2 := ((hΦc.comp (Continuous.prodMk continuous_const continuous_snd : Continuous
          fun z : G D n × (Fin n → Fin n → ℝ) => (g0, z.2))).tendsto (g0, x)).eventually
            (Metric.ball_mem_nhds _ (half_pos hδ))
        filter_upwards [h1, h2] with z hz1 hz2
        simp only [Metric.mem_ball, dist_eq_norm, Function.comp] at hz1 hz2
        calc ‖F (ι (nb' z.2) * z.1) - F (ι (nb' z.2) * g0)‖
            ≤ ‖F (ι (nb' z.2) * z.1) - F (ι (nb' x) * g0)‖ + ‖F (ι (nb' x) * g0) - F (ι (nb' z.2) * g0)‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ < δ / 2 + δ / 2 := add_lt_add hz1 (by rw [norm_sub_rev]; exact hz2)
          _ = δ := add_halves δ
      filter_upwards [hev] with g' hg'
      rw [dist_eq_norm]
      simp only [hdef]
      rw [← integral_sub (hint g') (hint g0)]
      have hbd : ∀ x, ‖F (ι (nb' x) * g') * ψ₀ x - F (ι (nb' x) * g0) * ψ₀ x‖ ≤ δ * ‖ψ₀ x‖ := by
        intro x
        rw [← sub_mul, norm_mul]
        by_cases hx : x ∈ tsupport ψ₀
        · exact mul_le_mul_of_nonneg_right (hg' x hx).le (norm_nonneg _)
        · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero, mul_zero, mul_zero]
      calc ‖∫ x, (F (ι (nb' x) * g') * ψ₀ x - F (ι (nb' x) * g0) * ψ₀ x)‖
          ≤ ∫ x, δ * ‖ψ₀ x‖ := norm_integral_le_of_norm_le ((hψ₀c.norm.integrable_of_hasCompactSupport
              hψ₀s.norm).const_mul δ) (Filter.Eventually.of_forall hbd)
        _ = δ * ∫ x, ‖ψ₀ x‖ := integral_const_mul _ _
        _ < δ * c0 := mul_lt_mul_of_pos_left (by linarith) hδ
        _ = ε := div_mul_cancel₀ ε hc0p.ne'
    have hinv : ∀ b0 : hermA D n, (∃ β : HermE D n, b0.1 = β.1.map (incA D)) → ∀ g', h (nb b0 * g') = h g' := by
      rintro b0 ⟨β, hβ⟩ g'
      have hb0 : b0 ∈ ratHerm D n := ⟨β.1, hβ.symm⟩
      simp only [hdef]
      congr 1
      funext x
      rw [← mul_assoc, hcomm x b0, mul_assoc, hF _ (hrat b0 hb0)]
    have hcoef : ∀ β g', PositivityTheory.PfSWUS.fc ψ lam 𝓖 nb h β g' = 0 := by
      intro β g'
      obtain ⟨β'', hβh, hβdet, hβchar⟩ := hchar β
      obtain ⟨hχc, hχn⟩ := hCh D n ψ hψ β
      set χ : hermA D n → ℂ := fun b => ψ (-halfTr (Matrix.trace (HMul.hMul (β.1.map (incA D)) b.1 : Mx D n n)))
        with hχ
      have hχadd : ∀ u v, χ (u + v) = χ u * χ v := by
        intro u v
        simp only [hχ, AddSubgroup.coe_add, Matrix.mul_add, Matrix.trace_add, halfTr, map_add, mul_add, neg_add]
        exact AddChar.map_add_eq_mul ψ _ _
      have hχper : ∀ l ∈ ratHerm D n, ∀ b, χ (l + b) = χ b := by
        intro l hl b
        have h1 : χ l = 1 := hPer D n ψ hψ β l hl
        rw [hχadd, h1, one_mul]
      have hχneg : ∀ x, χ (-(bx x)) = eTr β'' x := by
        intro x
        rw [← hβchar x (bx x) (hbx x)]
        simp only [hχ, AddSubgroup.coe_neg, Matrix.mul_neg, Matrix.trace_neg, halfTr, map_neg, mul_neg, neg_neg]
      obtain ⟨M, hM⟩ : ∃ M, ∀ c : hermA D n, ‖F (nb c * g')‖ ≤ M := by
        obtain ⟨M, hM⟩ := (hK.image (hcont.mul continuous_const : Continuous fun c => nb c * g')).exists_bound_of_continuousOn
          hFc.continuousOn
        refine ⟨M, fun c => ?_⟩
        obtain ⟨k, hk, e⟩ := hper g' c
        rw [e]
        exact hM _ ⟨k, hk, rfl⟩
      haveI : IsFiniteMeasure (lam.restrict 𝓖) :=
        ⟨by rw [Measure.restrict_apply_univ, hvol]; exact ENNReal.one_lt_top⟩
      have hG : Integrable (fun p : hermA D n × (Fin n → Fin n → ℝ) => F (ι (nb' p.2) * (nb p.1 * g')) * ψ₀ p.2 * χ p.1)
          ((lam.restrict 𝓖).prod volume) := by
        refine Integrable.mono' ((integrable_const M).mul_prod (hψ₀c.norm.integrable_of_hasCompactSupport hψ₀s.norm)) ?_ ?_
        · exact (((hFc.comp ((hιc.comp (hnb'c.comp continuous_snd)).mul ((hcont.comp continuous_fst).mul
            continuous_const))).mul (hψ₀c.comp continuous_snd)).mul (hχc.comp continuous_fst)).aestronglyMeasurable
        · refine Filter.Eventually.of_forall fun p => ?_
          rw [norm_mul, norm_mul, hχn, mul_one]
          have e : ι (nb' p.2) * (nb p.1 * g') = nb (bx p.2 + p.1) * g' := by rw [← mul_assoc, hbx, hadd]
          rw [e]
          exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
      have step3 : ∀ x, ∫ b in 𝓖, F (ι (nb' x) * (nb b * g')) * ψ₀ x * χ b ∂lam =
          PositivityTheory.PfSWUS.fc ψ lam 𝓖 nb F β g' * (ψ₀ x * eTr β'' x) := by
        intro x
        have e1 : ∀ b, F (ι (nb' x) * (nb b * g')) * ψ₀ x * χ b =
            (F (nb (b + bx x) * g') * χ (b + bx x)) * (χ (-(bx x)) * ψ₀ x) := by
          intro b
          have e2 : χ b = χ (b + bx x) * χ (-(bx x)) := by rw [← hχadd, add_neg_cancel_right]
          rw [← mul_assoc, hbx, ← hadd, add_comm (bx x) b, e2]
          ring
        simp_rw [e1]
        rw [integral_mul_const]
        have htr := Formalism.IndefR.Tow.fd_setIntegral_add hfd (f := fun b => F (nb b * g') * χ b)
          (fun l hl b => by rw [hadd, mul_assoc, hF _ (hrat l hl), hχper l hl b]) (bx x)
        rw [htr, hχneg]
        rw [show PositivityTheory.PfSWUS.fc ψ lam 𝓖 nb F β g' = ∫ b in 𝓖, F (nb b * g') * χ b ∂lam from rfl]
        ring
      have hfc : PositivityTheory.PfSWUS.fc ψ lam 𝓖 nb h β g' =
          PositivityTheory.PfSWUS.fc ψ lam 𝓖 nb F β g' * ∫ x, ψ₀ x * eTr β'' x := by
        have step1 : PositivityTheory.PfSWUS.fc ψ lam 𝓖 nb h β g' =
            ∫ b in 𝓖, ∫ x, F (ι (nb' x) * (nb b * g')) * ψ₀ x * χ b ∂volume ∂lam := by
          simp only [PositivityTheory.PfSWUS.fc, hdef, hχ]
          congr 1
          funext b
          rw [← integral_mul_const]
        rw [step1, integral_integral_swap hG]
        simp_rw [step3]
        rw [integral_const_mul]
      rw [hfc]
      by_cases hdet : β.1.det = 0
      · rw [hψ₀F β'' hβh (hβdet hdet), mul_zero]
      · rw [show PositivityTheory.PfSWUS.fc ψ lam 𝓖 nb F β g' = 0 from
          hΛ _ ⟨nb, lam, 𝓖, β, g', ⟨hnb, hlam, hfd, hvol⟩, hdet, rfl⟩, zero_mul]
    intro g'
    exact congrFun (hFZ D n ψ hψ nb lam 𝓖 ⟨hnb, hlam, hfd, hvol⟩ h hhc hinv hcoef) g'

  have hmRc : Continuous (mR : GR n → M2 n) := Units.continuous_val.comp continuous_subtype_val
  let Fam : G D n → M2 n → ℂ := fun h M => if hM : InG M then F (ι (toGR M hM) * h) else 0
  have hFam : ∀ h M (hM : InG M), Fam h M = F (ι (toGR M hM) * h) := fun h M hM => dif_pos hM
  let Γ : Set (M2 n) := {M | ∃ hM : InG M, ∃ γ ∈ GF D n, ∃ x : G D n, γ = x * ι (toGR M hM) ∧
    ∀ y'' : GR n, x * ι y'' = ι y'' * x}
  have hFamc : ∀ h, ContinuousOn (Fam h) {M | InG M} := by
    intro h
    rw [continuousOn_iff_continuous_restrict]
    have hc : Continuous fun M : ({M | InG M} : Set (M2 n)) => toGR M.1 M.2 := by
      apply Continuous.subtype_mk
      refine Units.continuous_iff.2 ⟨continuous_subtype_val, ?_⟩
      have hinv : ∀ M : ({M | InG M} : Set (M2 n)), (((toGR M.1 M.2 : GL (Fin n ⊕ Fin n) ℂ)⁻¹ : GL (Fin n ⊕ Fin n) ℂ) : M2 n) =
          -(JJ n * M.1ᴴ * JJ n) := by
        intro M
        apply Units.inv_eq_of_mul_eq_one_left
        show -(JJ n * M.1ᴴ * JJ n) * M.1 = 1
        have h2 : M.1ᴴ * JJ n * M.1 = JJ n := M.2
        rw [Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc M.1ᴴ, h2, JJ_sq, neg_neg]
      exact (((continuous_const.mul (continuous_subtype_val.matrix_conjTranspose)).mul continuous_const).neg).congr
        fun M => (hinv M).symm
    exact (hFc.comp ((hιc.comp hc).mul continuous_const)).congr fun M => (hFam h M.1 M.2).symm
  have hΓ2 : {M | InG M} ⊆ closure Γ := by
    intro M hM
    rw [mem_closure_iff]
    intro U hU hMU
    obtain ⟨γ, hγ, y', hy'O, x, hγx, hxc⟩ :=
      hD D n θ τ ι hθ hι (toGR M hM) {y | mR y ∈ U} (hU.preimage hmRc) hMU
    refine ⟨mR y', hy'O, y'.2, γ, hγ, x, ?_, hxc⟩
    rw [toGR_mR]
    exact hγx
  have hΓ3 : ∀ γM ∈ Γ, ∀ h, ∃ h', ∀ M, InG M → Fam h (γM * M) = Fam h' M := by
    rintro γM ⟨hγM, γ, hγ, x, hγx, hxc⟩ h
    refine ⟨x⁻¹ * h, fun M hM => ?_⟩
    have hprod : InG (γM * M) := (toGR γM hγM * toGR M hM).2
    rw [hFam _ _ hprod, hFam _ _ hM]
    have e : toGR (γM * M) hprod = toGR γM hγM * toGR M hM := by
      apply Subtype.ext; apply Units.ext; rfl
    have hy0 : ι (toGR γM hγM) = γ * x⁻¹ := by rw [hγx, hxc, mul_inv_cancel_right]
    have hxc' : x⁻¹ * ι (toGR M hM) = ι (toGR M hM) * x⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hxc, mul_assoc, mul_inv_cancel, mul_one]
    rw [e, map_mul, hy0]
    simp only [mul_assoc]
    rw [hF _ hγ, ← mul_assoc, hxc', mul_assoc]
  have hB0 : ∀ h M, InG M → ∫ x, Fam h (nU (herm x) * M) * ψ₀ x = 0 := by
    intro h M hM
    have e : ∀ x, Fam h (nU (herm x) * M) = F (ι (nb' x) * (ι (toGR M hM) * h)) := by
      intro x
      have hp : InG (nU (herm x) * M) := by
        have h2 : InG (mR (nb' x * toGR M hM)) := (nb' x * toGR M hM).2
        rwa [mR_mul, hnb', mR_toGR] at h2
      rw [hFam _ _ hp]
      have e2 : toGR (nU (herm x) * M) hp = nb' x * toGR M hM := by
        apply Subtype.ext; apply Units.ext
        show nU (herm x) * M = mR (nb' x) * M
        rw [hnb']
      rw [e2, map_mul, mul_assoc]
    simp_rw [e]
    exact hA _
  have hB := hTS n (G D n) Fam Γ hFamc (fun γ hγ => hγ.1) hΓ2 hΓ3 ψ₀ hψ₀c hψ₀s hB0
  obtain ⟨y, x0, hg, hx0⟩ := hSp D n θ τ ι hθ hι g
  have key : ∀ u : GR n, g * ι u = ι (y * u * y⁻¹) * g := by
    intro u
    calc g * ι u = ι y * (x0 * ι u) := by rw [hg, mul_assoc]
      _ = ι y * (ι u * x0) := by rw [hx0]
      _ = ι (y * u) * x0 := by rw [map_mul, mul_assoc]
      _ = ι (y * u * y⁻¹) * (ι y * x0) := by rw [← mul_assoc, ← map_mul, inv_mul_cancel_right]
      _ = ι (y * u * y⁻¹) * g := by rw [hg]
  have e : ∀ x, F (g * ι (a * nb' x * b)) = Fam g (mR (y * a) * nU (herm x) * mR (b * y⁻¹)) := by
    intro x
    have hp : InG (mR (y * a) * nU (herm x) * mR (b * y⁻¹)) := by
      have h2 : InG (mR (y * a * nb' x * (b * y⁻¹))) := (y * a * nb' x * (b * y⁻¹)).2
      rwa [mR_mul, mR_mul, mR_mul, hnb'] at h2
    have e3 : toGR (mR (y * a) * nU (herm x) * mR (b * y⁻¹)) hp = y * (a * nb' x * b) * y⁻¹ := by
      apply Subtype.ext; apply Units.ext
      show mR (y * a) * nU (herm x) * mR (b * y⁻¹) = mR (y * (a * nb' x * b) * y⁻¹)
      simp only [mR_mul, hnb', Matrix.mul_assoc]
    rw [hFam _ _ hp, key, e3]
  simp_rw [e]
  exact hB g _ _ (y * a).2 (b * y⁻¹).2
end PositivityTheory.Rg.Sw.Glob
