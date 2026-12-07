-- Prove2me | solution 2 for GlobalTheory.AdjLocIt.adj_locIt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:30:42.551877+00:00
-- url     : https://prove2.me/submissions/ee717c0b-2a53-41fe-a324-e5ddd7d20b38

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_a9.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockSignTransposeExchangesLocalGlActionsStatement
import Definitions.hex_af.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteSeriesModelUnitaryIrreducibleOrthonormal
import Definitions.hex_18.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_GvPairOfOrbitDerivCont
import Definitions.hex_64.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SmoothVectorsOfLieClosedFamilyStatement
import Definitions.hex_8a.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalFockIntertwinerAdjointExchangedPair
import Theorems.hex_95.hex_1d.Thm_GlobalTheory_AdjLocIt_weak_deriv
import Theorems.hex_48.hex_16.Thm_GlobalTheory_AdjLocIt_continuous_of_adj
import Theorems.hex_d2.hex_7f.Thm_GlobalTheory_AdjLocIt_conj_trace_of_lie
import Theorems.hex_8d.hex_70.Thm_GlobalTheory_AdjLocIt_gram_det_ne
import Theorems.hex_31.hex_9f.Thm_GlobalTheory_AdjLocIt_cont_rep_exp
import Theorems.hex_8a.hex_d8.Thm_GlobalTheory_AdjLocIt_inner_rep_exp
import Theorems.hex_9b.hex_de.Thm_GlobalTheory_AdjLocIt_neg_mem_lie
import Theorems.hex_b7.hex_9f.Thm_GlobalTheory_AdjLocIt_locS_add
import Theorems.hex_c5.hex_49.Thm_GlobalTheory_AdjLocIt_locS_smul
import Theorems.hex_52.hex_86.Thm_GlobalTheory_AdjLocIt_locS_neg
import Theorems.hex_b1.hex_d7.Thm_GlobalTheory_AdjLocIt_locT_neg
import Theorems.hex_94.hex_b1.Thm_GlobalTheory_AdjLocIt_exists_adj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_50.hex_bb.Thm_Formalism_IndefR_SchurOrthogonalityAlt_gp_exp_split
import Theorems.hex_5a.hex_b3.Thm_Formalism_IndefR_SchurOrthogonalityAlt_gp_rep_one
import Theorems.hex_12.hex_74.Thm_Formalism_IndefR_SchurOrthogonalityAlt_rep_mul
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_c8.hex_44.Thm_Formalism_L2_Theta_gram_det_ne
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_3c.hex_76.Thm_GlobalTheory_AdelicU_embOverOf_val
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_e1.hex_e7.Thm_GlobalTheory_AutFunCounterexample_gram_det_ne
import Theorems.hex_ac.hex_a1.Thm_GlobalTheory_AutMult_toFin_coe
import Theorems.hex_51.hex_f4.Thm_GlobalTheory_AutMult_toFin_coe_inf
import Theorems.hex_cf.hex_72.Thm_GlobalTheory_AutMult_toInf_coe
import Theorems.hex_99.hex_d5.Thm_GlobalTheory_AutMult_toInf_coe_fin
import Theorems.hex_22.hex_a8.Thm_GlobalTheory_AutMult_toRep_apply
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_9c.hex_a8.Thm_GlobalTheory_Cont_coeffAt_zero
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_3e.hex_c2.Thm_GlobalTheory_FockCompare_Chart_sm
import Theorems.hex_74.hex_e6.Thm_GlobalTheory_HolDict_ModelRep_model_rep
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_5b.hex_ff.Thm_GlobalTheory_Ker_ScalarProduct_BM_add_smul
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_37.hex_7c.Thm_GlobalTheory_OpTrace_trace_add
import Theorems.hex_07.hex_21.Thm_GlobalTheory_PlaceModel_IsBichar_neg_mul
import Theorems.hex_fb.hex_ef.Thm_GlobalTheory_RealWeil_Good_sm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_21.hex_3b.Thm_GlobalTheory_SmoothAutCheck_gram_det_ne
import Theorems.hex_9e.hex_06.Thm_GlobalTheory_SmoothGlob_stdOp_apply
import Theorems.hex_db.hex_2b.Thm_GlobalTheory_T_fock_sign_transpose_exchanges_local_gl_actions
import Theorems.hex_68.hex_70.Thm_GlobalTheory_T_smoothVectors_of_lie_closed_family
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
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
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
attribute [local simp] GlobalTheory.AdelicU.embOverOf_val
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.AutMult.toFin_coe
attribute [local simp] GlobalTheory.AutMult.toFin_coe_inf
attribute [local simp] GlobalTheory.AutMult.toInf_coe
attribute [local simp] GlobalTheory.AutMult.toInf_coe_fin
attribute [local simp] GlobalTheory.AutMult.toRep_apply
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
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
attribute [local simp] GlobalTheory.LFun.val_inv
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.RestrMeas.normHaar_self
attribute [local simp] GlobalTheory.SmoothGlob.stdOp_apply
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.PairLift GlobalTheory.Chain.RealIt
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.AdjLocIt
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
namespace GlobalTheory.AdjLocIt
theorem _root_.solution : ∀ (D : D7) (V W : HSp D) (S S' : D.what₂.Tau → SPar) (M : DSModel V S) (M' : DSModel W S') (τ : D.what₂.Tau) (aS aT : ℚ) (A : LPol W.rank V.rank →ₗ[ℂ] M'.H τ →ₗ[ℂ] M.H τ), LocIt M M' τ aS aT A → ∃ A' : LPol V.rank W.rank →ₗ[ℂ] M.H τ →ₗ[ℂ] M'.H τ, LocIt M' M τ aT aS A' := by
  intro D V W S S' M M' τ aS aT A hA
  obtain ⟨j, hjc, hj⟩ := GlobalTheory.T.fock_sign_transpose_exchanges_local_gl_actions V.rank W.rank (M.ε τ) (M'.ε τ)
  obtain ⟨A', hA'⟩ := exists_adj A j hjc hA.adj
  haveI := (GlobalTheory.HolDict.ModelRep.model_rep D V S M τ).1
  haveI := (GlobalTheory.HolDict.ModelRep.model_rep D W S' M' τ).1
  have hA'r : ∀ Q w y, ⟪y, A' Q w⟫_ℂ = ⟪A (j.symm Q) y, w⟫_ℂ := fun Q w y => by
    rw [← inner_conj_symm, hA' Q w y, inner_conj_symm]
  have hcont : ∀ Q, Continuous (A' Q) := fun Q =>
    continuous_of_adj (A' Q) fun y => ⟨A (j.symm Q) y, fun x => hA'r Q x y⟩
  have hcq : ∀ q : ℚ, starRingEnd ℂ (q : ℂ) = q := fun q => map_ratCast (starRingEnd ℂ) q

  have hsrc : ∀ Y ∈ lieAt W τ, ∀ Q w, HasDerivAt (fun t : ℝ => M'.rep τ (NormedSpace.exp (t • Y)) (A' Q w))
      (A' (locS (M'.ε τ) (M.ε τ) ((M'.fr τ * Y * (M'.fr τ)⁻¹).map (starRingEnd ℂ)) Q - ((aS : ℂ) * Y.trace) • Q) w) 0 := by
    intro Y hY Q w
    set Q₂ := locS (M'.ε τ) (M.ε τ) ((M'.fr τ * Y * (M'.fr τ)⁻¹).map (starRingEnd ℂ)) Q - ((aS : ℂ) * Y.trace) • Q
      with hQ₂
    set P₂ := locT (M.ε τ) (M'.ε τ) (M'.fr τ * Y * (M'.fr τ)⁻¹) (j.symm Q) + ((aS : ℂ) * Y.trace) • j.symm Q with hP₂
    have hjP : j P₂ = Q₂ := by
      have hc : starRingEnd ℂ ((aS : ℂ) * Y.trace) = -((aS : ℂ) * Y.trace) := by
        rw [map_mul, hcq, conj_trace_of_lie (gram_det_ne M' τ) hY, mul_neg]
      rw [hP₂, hQ₂, map_add, (hj _).1, hjc, AddEquiv.apply_symm_apply, hc, neg_smul, ← sub_eq_add_neg]
    have hg : Continuous fun t : ℝ => M'.rep τ (NormedSpace.exp (t • Y)) (A' Q₂ w) := cont_rep_exp M' τ hY _
    have hw : ∀ (y : M'.H τ) (t₀ : ℝ), HasDerivAt (fun s : ℝ => ⟪y, M'.rep τ (NormedSpace.exp (s • Y)) (A' Q w)⟫_ℂ)
        ⟪y, M'.rep τ (NormedSpace.exp (t₀ • Y)) (A' Q₂ w)⟫_ℂ t₀ := by
      intro y t₀
      have e : (fun s : ℝ => ⟪y, M'.rep τ (NormedSpace.exp (s • Y)) (A' Q w)⟫_ℂ) =
          fun s : ℝ => ⟪A (j.symm Q) (M'.rep τ (NormedSpace.exp ((-s) • Y)) y), w⟫_ℂ :=
        funext fun s => by rw [inner_rep_exp M' τ hY, hA'r]
      rw [e]
      set y₀ := M'.rep τ (NormedSpace.exp ((-t₀) • Y)) y with hy₀
      have h1 := hA.tgt (-Y) (neg_mem_lie hY) (j.symm Q) y₀
      have hv : -A (locT (M.ε τ) (M'.ε τ) (M'.fr τ * -Y * (M'.fr τ)⁻¹) (j.symm Q) + ((aS : ℂ) * (-Y).trace) • j.symm Q) y₀ =
          A P₂ y₀ := by
        rw [Matrix.mul_neg, Matrix.neg_mul, locT_neg, Matrix.trace_neg, mul_neg, neg_smul, LinearMap.neg_apply, ← neg_add,
          map_neg, LinearMap.neg_apply, neg_neg]
      rw [hv] at h1
      have h2 : HasDerivAt (fun s : ℝ => A (j.symm Q) (M'.rep τ (NormedSpace.exp ((-s) • Y)) y)) (A P₂ y₀) t₀ := by
        have h3 : HasDerivAt (fun s : ℝ => A (j.symm Q) (M'.rep τ (NormedSpace.exp ((s - t₀) • -Y)) y₀)) (A P₂ y₀) t₀ :=
          HasDerivAt.comp_sub_const t₀ t₀ (by rw [sub_self]; exact h1)
        refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
        show A (j.symm Q) (M'.rep τ (NormedSpace.exp ((-s) • Y)) y) = A (j.symm Q) (M'.rep τ (NormedSpace.exp ((s - t₀) • -Y)) y₀)
        rw [hy₀, ← ContinuousLinearMap.comp_apply, ← SchurOrthogonalityAlt.rep_mul M' τ (SchurOrthogonalityAlt.gp_exp_mem τ (neg_mem_lie hY) _)
          (SchurOrthogonalityAlt.gp_exp_mem τ hY _)]
        have e2 : NormedSpace.exp ((s - t₀) • -Y) * NormedSpace.exp ((-t₀) • Y) = NormedSpace.exp ((-s) • Y) := by
          rw [smul_neg, ← neg_smul, ← SchurOrthogonalityAlt.gp_exp_split]
          congr 2
          ring
        rw [e2]
      have h4 := h2.inner ℂ (hasDerivAt_const t₀ w)
      simp only [inner_zero_right, zero_add] at h4
      refine h4.congr_deriv ?_
      rw [inner_rep_exp M' τ hY t₀, ← hjP, hA'r, AddEquiv.symm_apply_apply]
    have h5 := weak_deriv (M'.H τ) _ _ hg hw 0
    simpa only [zero_smul, NormedSpace.exp_zero, SchurOrthogonalityAlt.gp_rep_one, ContinuousLinearMap.one_apply] using h5

  have htgt : ∀ X ∈ lieAt V τ, ∀ Q w, HasDerivAt (fun t : ℝ => A' Q (M.rep τ (NormedSpace.exp (t • X)) w))
      (-A' (locT (M'.ε τ) (M.ε τ) (M.fr τ * X * (M.fr τ)⁻¹) Q + ((aT : ℂ) * X.trace) • Q) w) 0 := by
    intro X hX Q w
    set Q₁ := locT (M'.ε τ) (M.ε τ) (M.fr τ * X * (M.fr τ)⁻¹) Q + ((aT : ℂ) * X.trace) • Q with hQ₁
    set P₁ := locS (M.ε τ) (M'.ε τ) ((M.fr τ * X * (M.fr τ)⁻¹).map (starRingEnd ℂ)) (j.symm Q) -
      ((aT : ℂ) * X.trace) • j.symm Q with hP₁
    have hjP : j P₁ = Q₁ := by
      have hc : starRingEnd ℂ ((aT : ℂ) * X.trace) = -((aT : ℂ) * X.trace) := by
        rw [map_mul, hcq, conj_trace_of_lie (gram_det_ne M τ) hX, mul_neg]
      rw [hP₁, hQ₁, map_sub, (hj _).2, hjc, AddEquiv.apply_symm_apply, hc, neg_smul, sub_neg_eq_add]
    have hg : Continuous fun t : ℝ => -A' Q₁ (M.rep τ (NormedSpace.exp (t • X)) w) :=
      ((hcont Q₁).comp (cont_rep_exp M τ hX w)).neg
    have hw : ∀ (y : M'.H τ) (t₀ : ℝ), HasDerivAt (fun s : ℝ => ⟪y, A' Q (M.rep τ (NormedSpace.exp (s • X)) w)⟫_ℂ)
        ⟪y, -A' Q₁ (M.rep τ (NormedSpace.exp (t₀ • X)) w)⟫_ℂ t₀ := by
      intro y t₀
      have e : (fun s : ℝ => ⟪y, A' Q (M.rep τ (NormedSpace.exp (s • X)) w)⟫_ℂ) =
          fun s : ℝ => ⟪M.rep τ (NormedSpace.exp ((-s) • X)) (A (j.symm Q) y), w⟫_ℂ :=
        funext fun s => by rw [hA'r, inner_rep_exp M τ hX]
      rw [e]
      have h1 := hA.src (-X) (neg_mem_lie hX) (j.symm Q) y
      have hv : A (locS (M.ε τ) (M'.ε τ) ((M.fr τ * -X * (M.fr τ)⁻¹).map (starRingEnd ℂ)) (j.symm Q) -
          ((aT : ℂ) * (-X).trace) • j.symm Q) y = -A P₁ y := by
        have em : (M.fr τ * -X * (M.fr τ)⁻¹).map (starRingEnd ℂ) = -(M.fr τ * X * (M.fr τ)⁻¹).map (starRingEnd ℂ) := by
          rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.map_neg _ (map_neg _)]
        rw [em, locS_neg, Matrix.trace_neg, mul_neg, neg_smul, LinearMap.neg_apply, hP₁]
        simp only [map_sub, map_add, map_neg, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.neg_apply]
        abel
      rw [hv] at h1
      have h2 : HasDerivAt (fun s : ℝ => M.rep τ (NormedSpace.exp ((-s) • X)) (A (j.symm Q) y))
          (M.rep τ (NormedSpace.exp ((-t₀) • X)) (-A P₁ y)) t₀ := by
        have h3 : HasDerivAt (fun s : ℝ => M.rep τ (NormedSpace.exp ((s - t₀) • -X)) (A (j.symm Q) y)) (-A P₁ y) t₀ :=
          HasDerivAt.comp_sub_const t₀ t₀ (by rw [sub_self]; exact h1)
        have h4 := ((M.rep τ (NormedSpace.exp ((-t₀) • X))).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t₀ h3
        refine h4.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
        show M.rep τ (NormedSpace.exp ((-s) • X)) (A (j.symm Q) y) =
          M.rep τ (NormedSpace.exp ((-t₀) • X)) (M.rep τ (NormedSpace.exp ((s - t₀) • -X)) (A (j.symm Q) y))
        rw [← ContinuousLinearMap.comp_apply, ← SchurOrthogonalityAlt.rep_mul M τ (SchurOrthogonalityAlt.gp_exp_mem τ hX _)
          (SchurOrthogonalityAlt.gp_exp_mem τ (neg_mem_lie hX) _)]
        have e2 : NormedSpace.exp ((-t₀) • X) * NormedSpace.exp ((s - t₀) • -X) = NormedSpace.exp ((-s) • X) := by
          rw [smul_neg, ← neg_smul, ← SchurOrthogonalityAlt.gp_exp_split]
          congr 2
          ring
        rw [e2]
      have h4 := h2.inner ℂ (hasDerivAt_const t₀ w)
      simp only [inner_zero_right, zero_add] at h4
      refine h4.congr_deriv ?_
      rw [inner_neg_right, ← hjP, hA'r, AddEquiv.symm_apply_apply, inner_rep_exp M τ hX t₀, map_neg, inner_neg_left]
    have h5 := weak_deriv (M'.H τ) _ _ hg hw 0
    simpa only [zero_smul, NormedSpace.exp_zero, SchurOrthogonalityAlt.gp_rep_one, ContinuousLinearMap.one_apply] using h5

  have hsm : ∀ Q w, A' Q w ∈ M'.sm τ := by
    intro Q w
    refine Submodule.subset_span ?_
    let δ : Matrix (Fin W.rank) (Fin W.rank) ℂ → LPol V.rank W.rank → LPol V.rank W.rank := fun Y Q =>
      locS (M'.ε τ) (M.ε τ) ((M'.fr τ * Y * (M'.fr τ)⁻¹).map (starRingEnd ℂ)) Q - ((aS : ℂ) * Y.trace) • Q
    have hadd : ∀ Q Y₁ Y₂, A' (δ (Y₁ + Y₂) Q) w = A' (δ Y₁ Q) w + A' (δ Y₂ Q) w := by
      intro Q Y₁ Y₂
      have em : (M'.fr τ * (Y₁ + Y₂) * (M'.fr τ)⁻¹).map (starRingEnd ℂ) =
          (M'.fr τ * Y₁ * (M'.fr τ)⁻¹).map (starRingEnd ℂ) + (M'.fr τ * Y₂ * (M'.fr τ)⁻¹).map (starRingEnd ℂ) := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.map_add _ (map_add _)]
      have e : δ (Y₁ + Y₂) Q = δ Y₁ Q + δ Y₂ Q := by
        show locS (M'.ε τ) (M.ε τ) ((M'.fr τ * (Y₁ + Y₂) * (M'.fr τ)⁻¹).map (starRingEnd ℂ)) Q - ((aS : ℂ) * (Y₁ + Y₂).trace) • Q =
          (locS (M'.ε τ) (M.ε τ) ((M'.fr τ * Y₁ * (M'.fr τ)⁻¹).map (starRingEnd ℂ)) Q - ((aS : ℂ) * Y₁.trace) • Q) +
          (locS (M'.ε τ) (M.ε τ) ((M'.fr τ * Y₂ * (M'.fr τ)⁻¹).map (starRingEnd ℂ)) Q - ((aS : ℂ) * Y₂.trace) • Q)
        rw [em, locS_add, LinearMap.add_apply, Matrix.trace_add, mul_add, add_smul]
        abel
      rw [e, map_add, LinearMap.add_apply]
    have hsmul : ∀ Q (c : ℝ) Y, A' (δ ((c : ℂ) • Y) Q) w = (c : ℂ) • A' (δ Y Q) w := by
      intro Q c Y
      have em : (M'.fr τ * ((c : ℂ) • Y) * (M'.fr τ)⁻¹).map (starRingEnd ℂ) =
          (c : ℂ) • (M'.fr τ * Y * (M'.fr τ)⁻¹).map (starRingEnd ℂ) := by
        rw [Matrix.mul_smul, Matrix.smul_mul]
        ext i k
        simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]
      have e : δ ((c : ℂ) • Y) Q = (c : ℂ) • δ Y Q := by
        show locS (M'.ε τ) (M.ε τ) ((M'.fr τ * ((c : ℂ) • Y) * (M'.fr τ)⁻¹).map (starRingEnd ℂ)) Q -
            ((aS : ℂ) * ((c : ℂ) • Y).trace) • Q =
          (c : ℂ) • (locS (M'.ε τ) (M.ε τ) ((M'.fr τ * Y * (M'.fr τ)⁻¹).map (starRingEnd ℂ)) Q - ((aS : ℂ) * Y.trace) • Q)
        rw [em, locS_smul, LinearMap.smul_apply, Matrix.trace_smul, smul_sub, smul_smul, smul_eq_mul, mul_left_comm]
      rw [e, map_smul, LinearMap.smul_apply]
    exact GlobalTheory.T.smoothVectors_of_lie_closed_family W.rank (gramAt D W τ) (M'.H τ) (M'.rep τ) (LPol V.rank W.rank) (fun Q => A' Q w) δ
      (gram_det_ne M' τ) (GlobalTheory.HolDict.ModelRep.model_rep D W S' M' τ).2.1 hadd hsmul (fun Y hY Q => hsrc Y hY Q w) Q
  refine ⟨A', hsm, ?_, fun Q y => ⟨A (j.symm Q) y, fun w => hA'r Q w y⟩, hsrc, htgt⟩
  obtain ⟨P, y, -, hne⟩ := hA.ne
  refine ⟨j P, A P y, hA.sm P y, fun h0 => hne ?_⟩
  have h1 := hA'r (j P) (A P y) y
  rw [h0, inner_zero_right, AddEquiv.symm_apply_apply] at h1
  exact inner_self_eq_zero.1 h1.symm
end GlobalTheory.AdjLocIt
