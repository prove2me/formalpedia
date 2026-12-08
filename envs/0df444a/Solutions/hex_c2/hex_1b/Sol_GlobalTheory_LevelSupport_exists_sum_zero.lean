-- Prove2me | solution 1 for GlobalTheory.LevelSupport.exists_sum_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T02:05:32.771165+00:00
-- url     : https://prove2.me/submissions/0826e952-f32a-437e-8ac6-20d411f35c07

import Mathlib
import Definitions.hex_c5.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalDegreeUpperC
import Definitions.hex_eb.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqTopOfTranslates
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_11.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockVectorsKilledHeisenbergAverageIsotropic
import Definitions.hex_e5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelFiniteThetaDatumNeZeroFrameAdjointSpec
import Definitions.hex_64.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpecialisedUniversalSeriesEqTwistedThetaSeries
import Definitions.hex_5a.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelFockVectorHeisenbergAverageIsotropicEqZero
import Theorems.hex_47.hex_83.Thm_GlobalTheory_LevelSupport_exists_val_ge
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_b9.hex_75.Thm_Formalism_L2_DIV_resS_oToS
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_ce.hex_1f.Thm_Formalism_L2_Indef_ColData_invZ_B
import Theorems.hex_99.hex_ca.Thm_Formalism_L2_Indef_ColData_invZ_sE
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_99.hex_ab.Thm_GlobalTheory_AdjDatumNe_toEAf_surjective
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_e0.hex_d7.Thm_GlobalTheory_DualPairCompare_embedding_xi_zero_ne_zero
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_e0.hex_6b.Thm_GlobalTheory_IdemModTwo_isSplitIdem_iff
import Theorems.hex_19.hex_77.Thm_GlobalTheory_IdemRes_resS_idem_eq_one
import Theorems.hex_24.hex_f6.Thm_GlobalTheory_IdemRes_toEAf_mem_of_finPart
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_5c.hex_cd.Thm_GlobalTheory_NormSum_Pair_eqv
import Theorems.hex_29.hex_71.Thm_GlobalTheory_PlaceDatum_finPart_mem_of_toEAf
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_de.hex_c0.Thm_GlobalTheory_SplitChart_chart_comp
import Theorems.hex_dd.hex_f8.Thm_GlobalTheory_SplitChart_comp_apply
import Theorems.hex_b6.hex_76.Thm_GlobalTheory_SplitHecke_isInt_Ov
import Theorems.hex_5b.hex_07.Thm_GlobalTheory_ThetaSupport_char_trace
import Theorems.hex_f2.hex_cf.Thm_GlobalTheory_ThetaSupport_exists_chart_levels
import Theorems.hex_42.hex_7a.Thm_GlobalTheory_ThetaSupport_exists_edge
import Theorems.hex_20.hex_a0.Thm_GlobalTheory_ThetaSupport_psiV_add
import Theorems.hex_11.hex_f8.Thm_GlobalTheory_ThetaSupport_psiV_natCast
import Theorems.hex_2d.hex_d0.Thm_GlobalTheory_ThetaSupport_symplO_vecMulVec
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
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
import Theorems.hex_f9.hex_85.Thm_P2M_Formalism_L2_Indef_ColData_invZ___f21f866b969d
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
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
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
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
attribute [local simp] Formalism.L2.Indef.ColData.invZ_B
attribute [local simp] Formalism.L2.Indef.ColData.invZ_sE
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IsLatticeEmb.extend_apply
attribute [local simp] GlobalTheory.LFun.val_inv
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.SkewModel.hypForm_apply
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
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
attribute [local simp] P2M_Formalism_L2_Indef_ColData_invZ___f21f866b969d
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero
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
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DefLift
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.AdelicScalar GlobalTheory.LiftRows GlobalTheory.LowRow
noncomputable section
open GlobalTheory GlobalTheory.LevelSupport
open GlobalTheory.IdemModTwo GlobalTheory.SplitHecke GlobalTheory.ThetaSupport
variable {D : D7}
set_option maxHeartbeats 2000000
open Classical
namespace GlobalTheory.LevelSupport
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsCharAF D.host.F ψ) (S T : HSp D)
    (βS : GL (Fin S.rank) (Datum.EAf D)) (βT : GL (Fin T.rank) (Datum.EAf D)) {e : AE D} {PP : Pl D.host.E}
    (he : Formalism.L2.NTheta.IsIdemAt e PP) (c : Fin T.rank → AE D) (hc : ∃ i, e * c i ≠ 0) (hr : T.rank ≤ S.rank) :
    ∃ (n : ℕ) (l : Fin n → Fin S.rank → AE D), 0 < n ∧ (∀ k a, e * l k a = l k a) ∧
      ∀ t, IsIntM (frMapAdj S T βS βT t) → IsUnit (topL T.rank (redM PP (frMapAdj S T βS βT t))).det →
        ∑ k, ψ (symplO S T t (vecMulVec c (l k))) = 0 := by
  haveI : Fintype (kP PP) := Fintype.ofFinite _
  obtain ⟨v, hv⟩ := (isSplitIdem_iff e).1 he.1
  have hπ := GlobalTheory.SplitChart.chart_comp hv
  set π := GlobalTheory.SplitChart.comp hv with hπdef
  obtain ⟨φ, hφ, hres⟩ := exists_chart_levels he hπ
  obtain ⟨x, hx, hx'⟩ := exists_edge hψ v
  obtain ⟨hi, -⟩ := GlobalTheory.IdemRes.resS_idem_eq_one D e PP he
  have hint : ∀ s : Formalism.L2.Herm.intAf D.host.F D.host.E, Valued.v (φ s) ≤ 1 := fun s => by
    obtain ⟨a, ha⟩ := GlobalTheory.AdjDatumNe.toEAf_surjective (D := D) s
    rw [← ha, hφ]
    refine isInt_Ov.1 ((hπ.2.2.2 a).1 (GlobalTheory.PlaceDatum.finPart_mem_of_toEAf ?_))
    rw [RingHom.map_mul, ha]
    exact mul_mem hi s.2
  have hx0 : Valued.v x ≠ 0 := fun h => by
    rw [map_eq_zero] at h
    have := psiV_natCast ψ hv 0 x
    rw [Nat.cast_zero, zero_mul, pow_zero, ← h] at this
    exact hx this
  let d : Fin T.rank → Fv D.host.F v := (βT⁻¹).val.map φ *ᵥ (π ∘ c)
  have hd : βT.val.map φ *ᵥ d = π ∘ c := by
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ φ.map_zero φ.map_one, Matrix.one_mulVec]
  obtain ⟨i₀, hi₀⟩ := hc
  obtain ⟨j, -, hj⟩ := Finset.univ.exists_max_image (fun i => Valued.v (d i)) ⟨i₀, Finset.mem_univ _⟩
  have hj0 : d j ≠ 0 := fun h => by
    have h0 : d = 0 := funext fun i => by
      have := hj i (Finset.mem_univ _)
      rwa [h, map_zero, le_zero_iff, map_eq_zero] at this
    rw [h0, Matrix.mulVec_zero] at hd
    exact hi₀ ((hπ.2.1 _).1 (congrFun hd i₀).symm)
  have hdj : Valued.v (d j) ≠ 0 := (Valuation.ne_zero_iff _).2 hj0
  have hξ : π (incA D D.host.xi0) ≠ 0 :=
    (_root_.map_ne_zero (π.comp (incA D))).2 (GlobalTheory.IndefiniteRowSideFullHecke.BesselData.embedding_xi_zero_ne_zero D)
  let rep : kP PP → 𝓞 D.host.E := fun κ => (Ideal.Quotient.mk_surjective κ).choose
  have hrep : ∀ κ, Ideal.Quotient.mk PP.asIdeal (rep κ) = κ := fun κ => (Ideal.Quotient.mk_surjective κ).choose_spec
  let b : kP PP → Fv D.host.F v := fun κ => φ (oToS D.host.F D.host.E (rep κ))
  have hb1 : ∀ κ, Valued.v (b κ) ≤ 1 := fun κ => hint _
  have hbres : ∀ (s : Formalism.L2.Herm.intAf D.host.F D.host.E) κ, resS D.host.F PP s = κ → Valued.v (φ s - b κ) < 1 := by
    intro s κ h
    have := hres (s - oToS D.host.F D.host.E (rep κ)) (by rw [map_sub, Formalism.L2.DIV.resS_oToS, hrep, h, sub_self])
    rwa [AddSubgroupClass.coe_sub, RingHom.map_sub] at this
  have hb0 : Valued.v (b 0) < 1 := by
    have := hbres 0 0 (map_zero _)
    rwa [ZeroMemClass.coe_zero, map_zero, zero_sub, Valuation.map_neg] at this
  have hbadd : ∀ κ κ', Valued.v (b (κ + κ') - b κ - b κ') < 1 := by
    intro κ κ'
    have := hbres (oToS D.host.F D.host.E (rep κ) + oToS D.host.F D.host.E (rep κ')) (κ + κ') (by
      rw [map_add, Formalism.L2.DIV.resS_oToS, Formalism.L2.DIV.resS_oToS, hrep, hrep])
    rw [AddMemClass.coe_add, RingHom.map_add] at this
    rw [← Valuation.map_neg, show -(b (κ + κ') - b κ - b κ') = b κ + b κ' - b (κ + κ') by ring]
    exact this
  have he1 : π e = 1 := by
    have := (hπ.2.1 (1 - e)).2 (by rw [mul_sub, mul_one, hv.1, sub_self])
    rwa [map_sub, map_one, sub_eq_zero, eq_comm] at this
  have hdense : ∀ y : Fv D.host.F v, Valued.v y ≤ 1 → ∃ κ, Valued.v (b κ - y) < 1 := by
    intro y hy
    obtain ⟨a, rfl⟩ := hπ.1 y
    have hw : finPart D (e * a) ∈ intAE D := (hπ.2.2.2 a).2 (isInt_Ov.2 hy)
    let s : Formalism.L2.Herm.intAf D.host.F D.host.E := ⟨toEAf D (e * a), GlobalTheory.IdemRes.toEAf_mem_of_finPart hw⟩
    refine ⟨resS D.host.F PP s, ?_⟩
    have h1 := hbres s _ rfl
    have h2 : φ s = π a := by
      change φ (toEAf D (e * a)) = π a
      rw [hφ, map_mul, he1, one_mul]
    rw [← Valuation.map_neg, neg_sub, ← h2]
    exact h1

  let s : Fv D.host.F v := -(x / (π (incA D D.host.xi0) * d j))
  choose l₀ hl₀ using fun (κ : Fin T.rank → kP PP) (a : Fin S.rank) =>
    hπ.1 (s * ∑ i, b (κ i) * φ ((βS⁻¹).val (Fin.castLE hr i) a))
  let eqv := Fintype.equivFin (Fin T.rank → kP PP)
  refine ⟨Fintype.card (Fin T.rank → kP PP), fun k a => e * l₀ (eqv.symm k) a, Fintype.card_pos,
    fun k a => by rw [← mul_assoc, hv.1], fun t ht ht' => ?_⟩
  set U := (frMapAdj S T βS βT t).map φ with hUdef
  have hU : U = (βS⁻¹).val.map φ * (adj S T t).map π * βT.val.map φ := by
    have : (adj S T t).map π = ((adj S T t).map (toEAf D)).map φ := Matrix.ext fun a b => (hφ _).symm
    rw [this, ← Matrix.map_mul, ← Matrix.map_mul]
    rfl
  let z : Fin T.rank → Fv D.host.F v := fun i => (U *ᵥ d) (Fin.castLE hr i)
  have hUint : ∀ a b, Valued.v (U a b) ≤ 1 := fun a b => hint ⟨_, ht a b⟩
  have hz : ∀ i, Valued.v (z i) ≤ Valued.v (d j) := fun i => by
    show Valued.v (∑ k, U (Fin.castLE hr i) k * d k) ≤ _
    refine Valuation.map_sum_le _ fun k _ => ?_
    rw [Valuation.map_mul]
    exact (mul_le_of_le_one_left' (hUint _ _)).trans (hj k (Finset.mem_univ _))
  have hpair : ∀ κ, ψ (symplO S T t (vecMulVec c fun a => e * l₀ κ a)) =
      psiV D.host.F ψ v (x / d j * ∑ i, b (κ i) * z i) := by
    intro κ
    have h1 : π (l₀ κ ⬝ᵥ adj S T t *ᵥ c) = s * ∑ i, b (κ i) * z i := by
      have h3 : π ∘ (adj S T t *ᵥ c) = (adj S T t).map π *ᵥ (π ∘ c) := funext fun a => RingHom.map_mulVec π _ _ a
      have h4 : U *ᵥ d = (βS⁻¹).val.map φ *ᵥ ((adj S T t).map π *ᵥ (π ∘ c)) := by
        rw [hU, ← Matrix.mulVec_mulVec, hd, ← Matrix.mulVec_mulVec]
      simp only [z, h4]
      rw [RingHom.map_dotProduct, h3]
      generalize (adj S T t).map π *ᵥ (π ∘ c) = w
      simp only [dotProduct, Matrix.mulVec, Function.comp_apply, hl₀, Matrix.map_apply, Finset.mul_sum, Finset.sum_mul,
        mul_assoc]
      exact Finset.sum_comm
    rw [symplO_vecMulVec, char_trace ψ hv, ← hπdef, RingHom.map_neg, RingHom.map_mul, h1]
    congr 1
    simp only [s]
    field_simp

  have hsmall : ∀ w', Valued.v w' < Valued.v (d j) → psiV D.host.F ψ v (x / d j * w') = 1 := fun w' h => by
    refine hx' _ ?_
    have : x / d j * w' = x * (w' / d j) := by ring
    rw [this, Valuation.map_mul, map_div₀]
    exact mul_lt_of_lt_one_right (zero_lt_iff.2 hx0) ((div_lt_one₀ (zero_lt_iff.2 hdj)).2 h)
  have hterm : ∀ y i, Valued.v y < 1 → Valued.v (y * z i) < Valued.v (d j) := fun y i h => by
    rw [Valuation.map_mul]
    exact (mul_le_mul_right (hz i) _).trans_lt (mul_lt_of_lt_one_left (zero_lt_iff.2 hdj) h)
  let χ : AddChar (Fin T.rank → kP PP) ℂ :=
    { toFun := fun κ => psiV D.host.F ψ v (x / d j * ∑ i, b (κ i) * z i)
      map_zero_eq_one' := hsmall _ (Valuation.map_sum_lt _ hdj fun i _ => hterm _ i hb0)
      map_add_eq_mul' := fun κ κ' => by
        change psiV D.host.F ψ v (x / d j * ∑ i, b ((κ + κ') i) * z i) =
          psiV D.host.F ψ v (x / d j * ∑ i, b (κ i) * z i) * psiV D.host.F ψ v (x / d j * ∑ i, b (κ' i) * z i)
        rw [← psiV_add ψ hv, ← mul_add, ← Finset.sum_add_distrib]
        have e2 : ∑ i, b ((κ + κ') i) * z i = ∑ i, (b (κ i) * z i + b (κ' i) * z i) +
            ∑ i, (b (κ i + κ' i) - b (κ i) - b (κ' i)) * z i := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Pi.add_apply]
          ring
        rw [e2, mul_add, psiV_add ψ hv, hsmall _ (Valuation.map_sum_lt _ hdj fun i _ => hterm _ i (hbadd _ _)), mul_one] }

  have hAB := Matrix.nonsing_inv_mul _ ht'
  set Ab := topL T.rank (redM PP (frMapAdj S T βS βT t)) with hAb
  let A : Matrix (Fin T.rank) (Fin T.rank) (Fv D.host.F v) := fun i k => U (Fin.castLE hr i) k
  let B : Matrix (Fin T.rank) (Fin T.rank) (Fv D.host.F v) := fun i k => b (Ab⁻¹ i k)
  have hBA : ∀ i k, Valued.v ((B * A) i k - if i = k then 1 else 0) < 1 := by
    intro i k
    let σ : Formalism.L2.Herm.intAf D.host.F D.host.E :=
      ∑ m, oToS D.host.F D.host.E (rep (Ab⁻¹ i m)) * ⟨frMapAdj S T βS βT t (Fin.castLE hr m) k, ht _ _⟩ -
        (if i = k then 1 else 0)
    have hσ : resS D.host.F PP σ = 0 := by
      have h1 := congrFun (congrFun hAB i) k
      rw [Matrix.mul_apply, Matrix.one_apply] at h1
      simp only [σ, map_sub, map_sum, map_mul, Formalism.L2.DIV.resS_oToS, hrep]
      rw [sub_eq_zero, apply_ite (resS D.host.F PP), map_one, map_zero, ← h1]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hAb, topL, dif_pos ⟨(Fin.castLE hr m).2, k.2⟩, redM, dif_pos (ht _ _)]
      rfl
    have h2 := hres σ hσ
    convert h2 using 2
    simp only [σ, AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul, RingHom.map_sub,
      map_sum, RingHom.map_mul]
    rw [Matrix.mul_apply]
    congr 1
    split_ifs <;> simp
  obtain ⟨i₁, hi₁⟩ := exists_val_ge Valued.v A B (fun i k => hb1 _) hBA d j hj0 (fun i => hj i (Finset.mem_univ _))
  have hzi : Valued.v (z i₁) = Valued.v (d j) := le_antisymm (hz i₁) hi₁
  have hz0 : z i₁ ≠ 0 := fun h => hdj (by rw [← hzi, h, map_zero])
  obtain ⟨κ₀, hκ₀⟩ := hdense (d j / z i₁) (by rw [map_div₀, hzi, div_self hdj])
  have hχ : χ ≠ 1 := by
    intro h
    have h1 : χ (Pi.single i₁ κ₀ : Fin T.rank → kP PP) = 1 := by rw [h, AddChar.one_apply]
    have e3 : ∑ i, b ((Pi.single i₁ κ₀ : Fin T.rank → kP PP) i) * z i = d j + ∑ i, (b ((Pi.single i₁ κ₀ : Fin T.rank → kP PP) i) * z i - if i = i₁ then d j else 0) := by
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
      ring
    have hw : Valued.v (∑ i, (b ((Pi.single i₁ κ₀ : Fin T.rank → kP PP) i) * z i - if i = i₁ then d j else 0)) < Valued.v (d j) := by
      refine Valuation.map_sum_lt _ hdj fun i _ => ?_
      by_cases hi : i = i₁
      · subst hi
        rw [if_pos rfl, Pi.single_eq_same]
        have : b κ₀ * z i - d j = (b κ₀ - d j / z i) * z i := by field_simp
        rw [this, Valuation.map_mul, ← hzi]
        exact mul_lt_of_lt_one_left (zero_lt_iff.2 (hzi ▸ hdj)) hκ₀
      · rw [if_neg hi, sub_zero, Pi.single_eq_of_ne hi]
        exact hterm _ i hb0
    change psiV D.host.F ψ v (x / d j * ∑ i, b ((Pi.single i₁ κ₀ : Fin T.rank → kP PP) i) * z i) = 1 at h1
    rw [e3, mul_add, div_mul_cancel₀ x hj0, psiV_add ψ hv, hsmall _ hw, mul_one] at h1
    exact hx h1
  rw [← (Equiv.sum_comp eqv.symm (fun κ => χ κ)).trans (AddChar.sum_eq_zero_of_ne_one hχ)]
  exact Finset.sum_congr rfl fun k _ => hpair _
end GlobalTheory.LevelSupport
