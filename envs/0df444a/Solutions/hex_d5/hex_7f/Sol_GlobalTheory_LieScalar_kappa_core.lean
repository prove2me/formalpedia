-- Prove2me | solution 1 for GlobalTheory.LieScalar.kappa_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:11:05.554015+00:00
-- url     : https://prove2.me/submissions/72c5806b-fb07-4fb2-9a33-6f058918fb9e

import Mathlib
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_1c.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulNonsingInvCancelRightGram
import Definitions.hex_5a.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactSubgroupsActOnFockVectorsAllSignaturesStatement
import Definitions.hex_ea.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSmoothFunctionsOfClosedRightDerivatives
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_29.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasDerivAtPhiCol
import Definitions.hex_27.hex_90.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LieActionFockOperatorsScalarsTrace
import Theorems.hex_c1.hex_53.Thm_GlobalTheory_LieScalar_hasDerivAt_dfac
import Theorems.hex_ea.hex_48.Thm_GlobalTheory_LieScalar_exp_conj_self
import Theorems.hex_79.hex_05.Thm_GlobalTheory_LieScalar_cart_sq
import Theorems.hex_cc.hex_5a.Thm_GlobalTheory_LieScalar_cart_mem_UH
import Theorems.hex_dd.hex_b1.Thm_GlobalTheory_LieScalar_part_add
import Theorems.hex_95.hex_af.Thm_GlobalTheory_LieScalar_partK_lie
import Theorems.hex_19.hex_30.Thm_GlobalTheory_LieScalar_partP_lie
import Theorems.hex_8f.hex_28.Thm_GlobalTheory_LieScalar_partP_anti
import Theorems.hex_16.hex_97.Thm_GlobalTheory_LieScalar_partK_diag
import Theorems.hex_8e.hex_9b.Thm_GlobalTheory_LieScalar_exp_mem_K
import Theorems.hex_17.hex_4c.Thm_GlobalTheory_LieScalar_exp_frame
import Theorems.hex_0f.hex_0f.Thm_GlobalTheory_LieScalar_der_add
import Theorems.hex_3f.hex_d4.Thm_GlobalTheory_LieScalar_cc_smul_one
import Theorems.hex_15.hex_58.Thm_GlobalTheory_LieScalar_real_lie
import Theorems.hex_f2.hex_4c.Thm_GlobalTheory_LieScalar_Jm_mem_K
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_7f.hex_fb.Thm_Formalism_IndefR_FWT_RhoIs_unique
import Theorems.hex_89.hex_a6.Thm_Formalism_IndefR_Lift_IsAdjOf_unique
import Theorems.hex_20.hex_f5.Thm_Formalism_IndefR_Lift_IsBu_unique
import Theorems.hex_f3.hex_37.Thm_Formalism_IndefR_Lift_IsIo_unique
import Theorems.hex_67.hex_a5.Thm_Formalism_IndefR_Lift_IsKap_unique
import Theorems.hex_2c.hex_cd.Thm_Formalism_IndefR_Lift_IsLamP_unique
import Theorems.hex_f3.hex_0f.Thm_Formalism_IndefR_Lift_IsThetaP_unique
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_45.hex_7c.Thm_GlobalTheory_Dec_IsFdegG_unique
import Theorems.hex_cf.hex_0b.Thm_GlobalTheory_Dec_IsOpOf_unique
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_ae.hex_0e.Thm_GlobalTheory_FinWeilForm_unique
import Theorems.hex_d1.hex_f7.Thm_GlobalTheory_GO_PlTie_WtEq_unique
import Theorems.hex_d2.hex_90.Thm_GlobalTheory_Grow_IsQuotIntL1_unique
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_56.hex_cd.Thm_GlobalTheory_HermitianGauss_mem_pts
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_b7.hex_4c.Thm_GlobalTheory_IdemModTwo_SplitAt_unique
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_c2.hex_7a.Thm_GlobalTheory_Mem_Lift_WeylAction_neg_mem_lieAt
import Theorems.hex_c8.hex_d3.Thm_GlobalTheory_PointAtPlaceHom_atTau_mul
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_e2.hex_49.Thm_GlobalTheory_RatAut_IsScalar_unique
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_50.hex_6d.Thm_GlobalTheory_SmoothAutCheck_exp_mem_UH
import Theorems.hex_da.hex_bf.Thm_GlobalTheory_SmoothAutCheck_gramAt_unit
import Theorems.hex_13.hex_c6.Thm_GlobalTheory_SmoothForms_RealPts_gramAt_unit
import Theorems.hex_64.hex_a9.Thm_GlobalTheory_SmoothForms_exp_mem_UH
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_e5.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_I2_IsU_unique
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HermitianGauss.mem_pts
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IsLatticeEmb.extend_apply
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
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.RealWeil GlobalTheory.Mem.Lift GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators GlobalTheory.LieFock
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LieScalar
open scoped Classical
variable {D : D7} {V W : HSp D} {θ : InfFam D} {ψ : AddChar (AF D.host.F) ℂ} {χS χT : (AE D)ˣ →* Circle}
  {ω : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)}
local notation "cc" => MvPolynomial.constantCoeff
namespace GlobalTheory.LieScalar
theorem _root_.solution {U : HSp D} {ι' : Type} (hθ : IsInfFam θ) (hω : IsWeilDatumO ψ V W χS χT ω)
    (ι : GA D U →* GA D V × GA D W) (hι : Continuous ι)
    (hgen : ∀ τ', ∀ X ∈ lieAt U τ', ∀ f, IsThetaFunO ψ V W f → ∃ G, IsThetaFunO ψ V W G ∧
      ∀ p z, HasDerivAt (fun t : ℝ => ω (p * ι (oneP θ U τ' X t)) f z) (ω p G z) 0)
    (C : Fr U) (τ : D.what₂.Tau) (E : MvPolynomial ι' ℂ →ₗ[ℂ] (WO V W → ℂ)) (hE : ∀ P, IsThetaFunO ψ V W (E P))
    (hinj : Function.Injective E) (Q : Matrix (Fin U.rank) (Fin U.rank) ℂ → Module.End ℂ (MvPolynomial ι' ℂ))
    (hQ : ∀ X Y, Q (X + Y) = Q X + Q Y) (κ : Matrix (Fin U.rank) (Fin U.rank) ℂ → ℂ)
    (hD : ∀ X ∈ lieAt U τ, ∀ P z, HasDerivAt (fun t : ℝ => ω (ι (oneP θ U τ X t)) (E P) z)
      (E (Q X P + κ X • P) z) 0)
    (x : Bool → ℤ) (sub : Matrix (Fin U.rank) (Fin U.rank) ℂ → MvPolynomial ι' ℂ →ₐ[ℂ] MvPolynomial ι' ℂ)
    (hsub : ∀ h R, cc (sub h R) = cc R)
    (hK : ∀ h ∈ Formalism.REAL.Kset (C.ε τ), ∀ P, ω (ι (C.elt θ τ h)) (E P) =
      (signBlockDeterminant (C.ε τ) true h ^ x true * signBlockDeterminant (C.ε τ) false h ^ x false) • E (sub h P))
    (X : Matrix (Fin U.rank) (Fin U.rank) ℂ) (hX : X ∈ lieAt U τ) :
    κ X = ∑ j, (C.fr τ * X * (C.fr τ)⁻¹) j j * (x (C.ε τ j) : ℂ) - cc (Q X 1) := by
  have hF : IsUnit (C.fr τ).det := (Matrix.isUnit_iff_isUnit_det _).1 (C.fr_unit τ)
  have hG := C.fr_gram τ
  have hP : ∀ X ∈ lieAt U τ, ∀ P p z, HasDerivAt (fun t : ℝ => ω (p * ι (oneP θ U τ X t)) (E P) z)
      (ω p (E (Q X P + κ X • P)) z) 0 := by
    intro X hX P p z
    obtain ⟨G, -, hG'⟩ := hgen τ X hX _ (hE P)
    have e : G = E (Q X P + κ X • P) := by
      funext w
      have h1 := hG' 1 w
      simp only [one_mul, map_one, Module.End.one_apply] at h1
      exact h1.unique (hD X hX P w)
    rw [← e]
    exact hG' p z
  have hadd : ∀ X ∈ lieAt U τ, ∀ Y ∈ lieAt U τ, κ (X + Y) = κ X + κ Y := by
    intro X hX Y hY
    have hXY : X + Y ∈ lieAt U τ := by
      have h1 : Xᴴ * gramAt D U τ + gramAt D U τ * X = 0 := hX
      have h2 : Yᴴ * gramAt D U τ + gramAt D U τ * Y = 0 := hY
      show (X + Y)ᴴ * gramAt D U τ + gramAt D U τ * (X + Y) = 0
      rw [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, add_add_add_comm, h1, h2, add_zero]
    let 𝒮 : Set (GA D U → ℂ) := {φ | ∃ f z, IsThetaFunO ψ V W f ∧ φ = fun g => ω (ι g) f z}
    have hc : ∀ φ ∈ 𝒮, Continuous φ := by
      rintro _ ⟨f, z, hf, rfl⟩
      exact (hω.om_cont f hf z).comp hι
    have hd : ∀ φ ∈ 𝒮, ∀ τ', ∀ Z ∈ lieAt U τ', ∃ φ' ∈ 𝒮, ∀ g,
        HasDerivAt (fun t : ℝ => φ (g * oneP θ U τ' Z t)) (φ' g) 0 := by
      rintro _ ⟨f, z, hf, rfl⟩ τ' Z hZ
      obtain ⟨G, hG', h⟩ := hgen τ' Z hZ f hf
      refine ⟨_, ⟨G, z, hG', rfl⟩, fun g => ?_⟩
      simpa only [map_mul] using h (ι g) z
    have key : E (Q (X + Y) 1 + κ (X + Y) • 1) = E (Q X 1 + κ X • 1) + E (Q Y 1 + κ Y • 1) := by
      funext z
      exact der_add hθ 𝒮 hc hd (φ := fun g => ω (ι g) (E 1) z) ⟨_, z, hE 1, rfl⟩ hX hY hXY
        (hD X hX 1 z) (hD Y hY 1 z) (hD _ hXY 1 z)
    rw [← map_add] at key
    have k2 := congrArg cc (hinj key)
    rw [hQ] at k2
    simp only [LinearMap.add_apply, map_add, cc_smul_one] at k2
    linear_combination k2
  have h0 : κ 0 = 0 := by
    have h1 : (0 : Matrix (Fin U.rank) (Fin U.rank) ℂ) ∈ lieAt U τ := by
      show (0 : Matrix (Fin U.rank) (Fin U.rank) ℂ)ᴴ * gramAt D U τ + gramAt D U τ * 0 = 0
      simp
    have := hadd 0 h1 0 h1
    rw [add_zero] at this
    linear_combination -this
  have hQ0 : Q 0 = 0 := by
    have := hQ 0 0
    rw [add_zero] at this
    exact left_eq_add.1 this
  have hQn : ∀ X, Q (-X) = -Q X := fun X => by
    have := hQ X (-X)
    rw [add_neg_cancel, hQ0] at this
    exact (neg_eq_of_add_eq_zero_right this.symm).symm
  have hlie : ∀ {Z}, (Zᴴ * gramAt D U τ + gramAt D U τ * Z = 0) → Z ∈ lieAt U τ := fun h => h
  have hXl : Xᴴ * gramAt D U τ + gramAt D U τ * X = 0 := hX
  have hKc : κ (partK (C.fr τ) (C.ε τ) X) = ∑ j, (C.fr τ * X * (C.fr τ)⁻¹) j j * (x (C.ε τ j) : ℂ) -
      cc (Q (partK (C.fr τ) (C.ε τ) X) 1) := by
    have hZ := hlie (partK_lie hF hG hXl)
    have e1 : ∀ t : ℝ, ω (ι (oneP θ U τ (partK (C.fr τ) (C.ε τ) X) t)) (E 1) =
        (signBlockDeterminant (C.ε τ) true (NormedSpace.exp (t • (C.fr τ * partK (C.fr τ) (C.ε τ) X * (C.fr τ)⁻¹))) ^ x true *
          signBlockDeterminant (C.ε τ) false (NormedSpace.exp (t • (C.fr τ * partK (C.fr τ) (C.ε τ) X * (C.fr τ)⁻¹))) ^ x false) •
          E 1 := by
      intro t
      have h1 := hK _ (exp_mem_K hF hG hXl t) 1
      rw [map_one (sub _), Fr.elt, exp_frame hF] at h1
      exact h1
    have e2 : E (Q (partK (C.fr τ) (C.ε τ) X) 1 + κ (partK (C.fr τ) (C.ε τ) X) • 1) =
        E ((∑ j, (C.fr τ * partK (C.fr τ) (C.ε τ) X * (C.fr τ)⁻¹) j j * (x (C.ε τ j) : ℂ)) • 1) := by
      funext z
      have h1 := (hasDerivAt_dfac (C.ε τ) x (C.fr τ * partK (C.fr τ) (C.ε τ) X * (C.fr τ)⁻¹)).mul_const (E 1 z)
      have h2 := hD _ hZ 1 z
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
      refine h2.unique (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_))
      simp only [e1, Pi.smul_apply, smul_eq_mul]
    have k2 := congrArg cc (hinj e2)
    simp only [map_add, cc_smul_one, partK_diag hF] at k2
    linear_combination k2
  have hPc : κ (partP (C.fr τ) (C.ε τ) X) = -cc (Q (partP (C.fr τ) (C.ε τ) X) 1) := by
    have hZl := partP_lie hF hG hXl
    have hZ := hlie hZl
    set Z := partP (C.fr τ) (C.ε τ) X with hZdef
    have hnZ : -Z ∈ lieAt U τ := WeylAction.neg_mem_lieAt hZ
    have hnZl : (-Z)ᴴ * gramAt D U τ + gramAt D U τ * (-Z) = 0 := hnZ
    have hu := GlobalTheory.SmoothForms.RealPts.gramAt_unit U τ
    have hJU : cartM (C.fr τ) (C.ε τ) ∈ Formalism.QuantumDeterminants.UH (gramAt D U τ) := cart_mem_UH hF hG
    have hcomm : ∀ t : ℝ, C.elt θ τ (Formalism.REAL.Jm (C.ε τ)) * oneP θ U τ Z t =
        oneP θ U τ (-Z) t * C.elt θ τ (Formalism.REAL.Jm (C.ε τ)) := by
      intro t
      show atTau θ U τ (cartM (C.fr τ) (C.ε τ)) * atTau θ U τ (NormedSpace.exp (t • Z)) =
        atTau θ U τ (NormedSpace.exp (t • (-Z))) * atTau θ U τ (cartM (C.fr τ) (C.ε τ))
      rw [← GlobalTheory.PointAtPlaceHom.atTau_mul hθ U τ hJU (GlobalTheory.SmoothForms.exp_mem_UH hu (real_lie t hZl)),
        ← GlobalTheory.PointAtPlaceHom.atTau_mul hθ U τ (GlobalTheory.SmoothForms.exp_mem_UH hu (real_lie t hnZl)) hJU,
        exp_conj_self (cart_sq hF) (B' := t • (-Z))]
      rw [Matrix.mul_smul, Matrix.smul_mul, partP_anti hF]
    obtain ⟨dd, hdd⟩ : ∃ dd : ℂ, dd = signBlockDeterminant (C.ε τ) true (Formalism.REAL.Jm (C.ε τ)) ^ x true *
        signBlockDeterminant (C.ε τ) false (Formalism.REAL.Jm (C.ε τ)) ^ x false := ⟨_, rfl⟩
    have hKJ := hK _ (Jm_mem_K (C.ε τ))
    rw [← hdd] at hKJ
    have hE1 : E 1 ≠ 0 := fun h => one_ne_zero (hinj (h.trans (map_zero E).symm))
    have hd0 : dd ≠ 0 := by
      intro h
      have h1 := hKJ 1
      rw [h, zero_smul] at h1
      apply hE1
      have h2 := congrArg (ω (ι (C.elt θ τ (Formalism.REAL.Jm (C.ε τ)))⁻¹)) h1
      rw [map_zero, ← Module.End.mul_apply, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one,
        Module.End.one_apply] at h2
      exact h2
    have key : E (sub (Formalism.REAL.Jm (C.ε τ)) (Q Z 1 + κ Z • 1)) = E (Q (-Z) 1 + κ (-Z) • 1) := by
      funext z
      have h1 := hP Z hZ 1 (ι (C.elt θ τ (Formalism.REAL.Jm (C.ε τ)))) z
      have h2 := (hP (-Z) hnZ 1 1 z).const_mul dd
      rw [hKJ, Pi.smul_apply, smul_eq_mul] at h1
      simp only [map_one, Module.End.one_apply] at h2
      have h3 : dd * E (sub (Formalism.REAL.Jm (C.ε τ)) (Q Z 1 + κ Z • 1)) z = dd * E (Q (-Z) 1 + κ (-Z) • 1) z := by
        refine h1.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_))
        have h4 := hKJ 1
        rw [map_one (sub _)] at h4
        beta_reduce
        rw [← map_mul ι, hcomm, map_mul ι, map_mul ω, Module.End.mul_apply, h4, map_smul, Pi.smul_apply, smul_eq_mul,
          one_mul]
      exact mul_left_cancel₀ hd0 h3
    have k2 := congrArg cc (hinj key)
    rw [hsub, hQn] at k2
    simp only [LinearMap.neg_apply, map_add, map_neg, cc_smul_one] at k2
    have k3 := hadd Z hZ (-Z) hnZ
    rw [add_neg_cancel, h0] at k3
    linear_combination (1 / 2 : ℂ) * k2 - (1 / 2 : ℂ) * k3
  have hs := part_add (F := C.fr τ) (ε := C.ε τ) (X := X)
  have h1 := hadd _ (hlie (partK_lie hF hG hXl)) _ (hlie (partP_lie hF hG hXl))
  have h2 := hQ (partK (C.fr τ) (C.ε τ) X) (partP (C.fr τ) (C.ε τ) X)
  rw [hs] at h1 h2
  rw [h1, h2, hKc, hPc, LinearMap.add_apply, map_add]
  ring
end GlobalTheory.LieScalar
