-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.VacF.rot_DG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:53:20.120009+00:00
-- url     : https://prove2.me/submissions/8e89311f-4f4d-4107-ab4b-7b4e0175d6a8

import Definitions.hex_99.hex_73.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_IsSchwartzSmul
import Definitions.hex_36.hex_e9.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_RotDG
import Theorems.hex_20.hex_3a.Thm_PositivityTheory_Rg_Sw_Glob_VacF_cpos
import Theorems.hex_b1.hex_81.Thm_PositivityTheory_Rg_Sw_Glob_VacF_tabs
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_9c.hex_a8.Thm_GlobalTheory_Cont_coeffAt_zero
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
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
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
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
import Theorems.hex_88.hex_e3.Thm_PositivityTheory_Rg_Sw_Glob_VacB_inG_mM
import Theorems.hex_5c.hex_f8.Thm_PositivityTheory_Rg_Sw_Glob_VacB_inG_nU
import Theorems.hex_ec.hex_e8.Thm_PositivityTheory_Rg_Sw_Glob_VacB_inG_nbar
import Theorems.hex_09.hex_4b.Thm_PositivityTheory_Rg_Sw_Glob_VacB_inK_kth
import Theorems.hex_af.hex_a5.Thm_PositivityTheory_Rg_Sw_Glob_VacB_mR_mkG
import Theorems.hex_3e.hex_b8.Thm_PositivityTheory_Rg_Sw_Glob_VacC_chN_DG
import Theorems.hex_e0.hex_50.Thm_PositivityTheory_Rg_Sw_Glob_VacC_ftLoc_eq
import Theorems.hex_40.hex_67.Thm_PositivityTheory_Rg_Sw_Glob_VacC_levF_diag
import Theorems.hex_2e.hex_d8.Thm_PositivityTheory_Rg_Sw_Glob_VacD_dR_conjTranspose
import Theorems.hex_15.hex_6f.Thm_PositivityTheory_Rg_Sw_Glob_VacD_dR_neg
import Theorems.hex_5e.hex_98.Thm_PositivityTheory_Rg_Sw_Glob_VacD_kth_decomp
import Theorems.hex_73.hex_4a.Thm_PositivityTheory_Rg_Sw_Glob_VacE_coord_const
import Theorems.hex_7d.hex_81.Thm_PositivityTheory_Rg_Sw_Glob_VacE_coord_gamma
import Theorems.hex_fc.hex_cd.Thm_PositivityTheory_Rg_Sw_Glob_VacE_isSch_DG
import Theorems.hex_e2.hex_f0.Thm_PositivityTheory_Rg_Sw_Glob_VacE_rhoT_eq
import Theorems.hex_3c.hex_a2.Thm_PositivityTheory_Rg_Sw_Glob_VacS_ftG_DG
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
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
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
attribute [local simp] PositivityTheory.Rg.Sw.Glob.VacB.mR_mkG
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
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct ComplexOrder
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.VacF
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.VacS PositivityTheory.Rg.Sw.Glob.VacB PositivityTheory.Rg.Sw.Glob.VacC
  PositivityTheory.Rg.Sw.Glob.VacD PositivityTheory.Rg.Sw.Glob.VacE
variable {D : D7} {n : ℕ} {V : HSp D} {ψ : AddChar (AF D.host.F) ℂ} {χ : (AE D)ˣ →* Circle} {θ : InfFam D}
  {μ : Measure (Mx D V.rank n)} {ω : G D n →* Module.End ℂ (schwartzA θ V.rank n)} {H : G D n → ℝ≥0}
  {l : D.what₂.Tau → ℝ} {s : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ} {ν : Measure (GA D V)}
  {τ : D.what₂.Tau} {ε : Fin V.rank → Bool} {fr : Matrix (Fin V.rank) (Fin V.rank) ℂ} {ι : GR n →* G D n}
namespace PositivityTheory.Rg.Sw.Glob.VacF
theorem _root_.solution (hC : Cx D n V ψ χ θ μ ω H l s ν τ ε fr ι) (hl0 : l τ ≠ 0) (hN : LawN) (hNb : LawNbar) (hLM : LocMul)
    (hGZ : GZSch) (L : GR n → ((Fin V.rank → Fin n → ℂ) → ℂ) → ((Fin V.rank → Fin n → ℂ) → ℂ))
    (hL : IsLocFact ω τ fr ι L) (e : ℤ)
    (hlev : ∀ (y : GR n) (a : Matrix (Fin n) (Fin n) ℂ), IsUnit a.det → mR y = mM a → ∀ f, IsSch f → L y f = levF e a f)
    (φ : Fin n → ℝ) (hφ : ∀ j, 0 < Real.cos (φ j)) (K : ℂ) :
    L (mkG (kth φ) (inK_kth φ).1) (DG K (fun _ _ => ((cLoc l τ : ℝ) : ℂ))) =
      DG (K * ∏ a, ∏ j, ((Real.cos (φ j) : ℂ) + Complex.I * (rhoT (tLoc l τ) ε a : ℂ) * (Real.sin (φ j) : ℂ)))
        (fun _ _ => ((cLoc l τ : ℝ) : ℂ)) := by
  have hc : 0 < cLoc l τ := cpos hl0
  have hta : |tLoc l τ| = cLoc l τ := tabs
  have ht2 : (tLoc l τ) ^ 2 = (cLoc l τ) ^ 2 := by rw [← hta, sq_abs]
  have hσ : ∀ a, (VacC.sigR ε a) ^ 2 = 1 := by intro a; unfold VacC.sigR; split_ifs <;> norm_num
  have hX1 : (dR fun j => Real.tan (φ j))ᴴ = dR fun j => Real.tan (φ j) := dR_conjTranspose _
  have hX2 : (dR fun j => -(Real.sin (φ j) * Real.cos (φ j)))ᴴ = dR fun j => -(Real.sin (φ j) * Real.cos (φ j)) :=
    dR_conjTranspose _
  have hDd : IsUnit (dR fun j => (Real.cos (φ j))⁻¹).det := by
    rw [isUnit_iff_ne_zero, dR, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun j _ => by
      have := (hφ j).ne'; exact_mod_cast inv_ne_zero this
  set g1 := mkG (nU (dR fun j => Real.tan (φ j))) (inG_nU _ hX1) with hg1
  set g2 := mkG (nbar (dR fun j => -(Real.sin (φ j) * Real.cos (φ j)))) (inG_nbar _ hX2) with hg2
  set g3 := mkG (mM (dR fun j => (Real.cos (φ j))⁻¹)) (inG_mM _ hDd) with hg3
  have hk : mkG (kth φ) (inK_kth φ).1 = g1 * g2 * g3 := by
    apply Subtype.ext; apply Units.ext
    exact kth_decomp φ (fun j => (hφ j).ne')
  have hf0 : IsSch (DG (n := n) K (fun _ _ => ((cLoc l τ : ℝ) : ℂ))) := isSch_DG hGZ ε (tLoc l τ) (cLoc l τ) hc hta K
  rw [hk, hLM D n V ψ χ θ μ ω H l s ν τ ε fr ι hC L hL (g1 * g2) g3 _ hf0,
    hLM D n V ψ χ θ μ ω H l s ν τ ε fr ι hC L hL g1 g2 _ (hL.1 g3 _ hf0)]
  have h3 : L g3 (DG (n := n) K (fun _ _ => ((cLoc l τ : ℝ) : ℂ))) =
      DG (n := n) (K * (∏ j, (((Real.cos (φ j))⁻¹ : ℝ) : ℂ)) ^ V.rank)
        (fun _ j => ((cLoc l τ : ℝ) : ℂ) * ((((Real.cos (φ j))⁻¹ : ℝ) : ℂ) ^ 2)) := by
    rw [hlev g3 _ hDd rfl _ hf0]
    exact levF_diag e (fun j => (Real.cos (φ j))⁻¹) (fun j => inv_pos.2 (hφ j)) K _
  have hf3 := hL.1 g3 _ hf0
  rw [h3] at hf3 ⊢
  set K1 : ℂ := K * (∏ j, (((Real.cos (φ j))⁻¹ : ℝ) : ℂ)) ^ V.rank with hK1
  set γ1 : Fin V.rank → Fin n → ℂ := fun _ j => ((cLoc l τ : ℝ) : ℂ) * ((((Real.cos (φ j))⁻¹ : ℝ) : ℂ) ^ 2) with hγ1
  have hre1 : ∀ a j, 0 < (γ1 a j).re := by
    intro a j
    rw [hγ1]; simp only
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    have := inv_pos.2 (hφ j); positivity
  set γ2 : Fin V.rank → Fin n → ℂ := fun a j => ((-tLoc l τ : ℝ) : ℂ) ^ 2 * (((VacC.sigR ε a : ℝ) : ℂ) ^ 2) / γ1 a j -
    Complex.I * (tLoc l τ : ℂ) * ((VacC.sigR ε a : ℝ) : ℂ) * ((Real.sin (φ j) * Real.cos (φ j) : ℝ) : ℂ) with hγ2
  have hX2' : -(dR fun j => -(Real.sin (φ j) * Real.cos (φ j))) = dR fun j => Real.sin (φ j) * Real.cos (φ j) := by
    rw [dR_neg]; congr 1; funext j; ring
  have hin : (fun v => chN ε (tLoc l τ) (-(dR fun j => -(Real.sin (φ j) * Real.cos (φ j)))) v *
      ftLoc ε (-tLoc l τ) (DG K1 γ1) v) = DG (K1 * ∏ a, ∏ j, ((Real.pi : ℂ) / γ1 a j)) γ2 := by
    funext v
    rw [ftLoc_eq, ftG_DG _ _ _ _ hre1, hX2']
    exact chN_DG ε (tLoc l τ) (fun j => Real.sin (φ j) * Real.cos (φ j)) _ _ v
  have hre2 : ∀ a j, 0 < (γ2 a j).re := by
    intro a j
    have e : γ2 a j = ((((-tLoc l τ) ^ 2 * (VacC.sigR ε a) ^ 2 / (cLoc l τ * ((Real.cos (φ j))⁻¹) ^ 2)) : ℝ) : ℂ) -
        Complex.I * (((tLoc l τ * VacC.sigR ε a * (Real.sin (φ j) * Real.cos (φ j))) : ℝ) : ℂ) := by
      rw [hγ2, hγ1]; push_cast; ring
    rw [e, Complex.sub_re, Complex.ofReal_re, Complex.re_mul_ofReal, Complex.I_re, zero_mul, sub_zero, hσ a, mul_one, neg_sq]
    have htne : tLoc l τ ≠ 0 := by intro h0; rw [h0, abs_zero] at hta; linarith
    have := inv_pos.2 (hφ j)
    positivity
  set K2 : ℂ := K1 * ∏ a, ∏ j, ((Real.pi : ℂ) / γ1 a j) with hK2
  set γ3 : Fin V.rank → Fin n → ℂ := fun a j => ((tLoc l τ : ℝ) : ℂ) ^ 2 * (((VacC.sigR ε a : ℝ) : ℂ) ^ 2) / γ2 a j with hγ3
  set C0 : ℂ := ((|tLoc l τ| / Real.pi : ℝ) : ℂ) ^ (2 * V.rank * n) with hC0
  have h2 : (fun u => C0 * ftLoc ε (tLoc l τ) (DG K2 γ2) u) = DG (C0 * (K2 * ∏ a, ∏ j, ((Real.pi : ℂ) / γ2 a j))) γ3 := by
    funext u
    rw [ftLoc_eq, ftG_DG _ _ _ _ hre2]
    unfold DG
    ring
  have hf2 := hL.1 g2 _ hf3
  rw [hNb D n V ψ χ θ μ ω H l s ν τ ε fr ι hC L hL g2 _ hX2 rfl _ hf3, hin, h2] at hf2
  rw [hNb D n V ψ χ θ μ ω H l s ν τ ε fr ι hC L hL g2 _ hX2 rfl _ hf3, hin, h2]
  rw [hN D n V ψ χ θ μ ω H l s ν τ ε fr ι hC L hL g1 _ hX1 rfl _ hf2]
  funext u
  refine (chN_DG ε (tLoc l τ) (fun j => Real.tan (φ j)) _ _ u).trans ?_
  have hγ4 : (fun a j => γ3 a j - Complex.I * (tLoc l τ : ℂ) * ((VacC.sigR ε a : ℝ) : ℂ) * ((Real.tan (φ j) : ℝ) : ℂ)) =
      fun _ _ => ((cLoc l τ : ℝ) : ℂ) := by
    funext a j
    rw [hγ3, hγ2, hγ1]
    simp only
    rw [Real.tan_eq_sin_div_cos]
    exact coord_gamma (cLoc l τ) (tLoc l τ) (VacC.sigR ε a) (Real.cos (φ j)) (Real.sin (φ j)) hc ht2 (hσ a) (hφ j)
      (Real.sin_sq_add_cos_sq _)
  have hK : C0 * (K2 * ∏ a, ∏ j, ((Real.pi : ℂ) / γ2 a j)) =
      K * ∏ a, ∏ j, ((Real.cos (φ j) : ℂ) + Complex.I * (rhoT (tLoc l τ) ε a : ℂ) * (Real.sin (φ j) : ℂ)) := by
    have p1 : (∏ j, (((Real.cos (φ j))⁻¹ : ℝ) : ℂ)) ^ V.rank = ∏ _a : Fin V.rank, ∏ j, (((Real.cos (φ j))⁻¹ : ℝ) : ℂ) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have p2 : ((|tLoc l τ| / Real.pi : ℝ) : ℂ) ^ (2 * V.rank * n) =
        ∏ _a : Fin V.rank, ∏ _j : Fin n, (((|tLoc l τ| / Real.pi : ℝ) : ℂ) ^ 2) := by
      rw [Finset.prod_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.card_univ, Fintype.card_fin,
        ← pow_mul, ← pow_mul]
      ring_nf
    have hc1 : ∀ a j, (((Real.cos (φ j))⁻¹ : ℝ) : ℂ) * ((Real.pi : ℂ) / γ1 a j) * ((Real.pi : ℂ) / γ2 a j) *
        (((|tLoc l τ| / Real.pi : ℝ) : ℂ) ^ 2) =
        (Real.cos (φ j) : ℂ) + Complex.I * (rhoT (tLoc l τ) ε a : ℂ) * (Real.sin (φ j) : ℂ) := by
      intro a j
      rw [hγ2, hγ1]
      simp only
      rw [coord_const (cLoc l τ) (tLoc l τ) (VacC.sigR ε a) (Real.cos (φ j)) (Real.sin (φ j)) hc ht2 (hσ a) (hφ j)
        (Real.sin_sq_add_cos_sq _), rhoT_eq (tLoc l τ) (cLoc l τ) hta hc ε a]
      push_cast
      ring
    rw [hC0, hK2, hK1, p1, p2, ← Finset.prod_congr rfl (fun a _ => Finset.prod_congr rfl (fun j _ => hc1 a j))]
    simp only [Finset.prod_mul_distrib]
    ring
  rw [hγ4, hK]
end PositivityTheory.Rg.Sw.Glob.VacF
