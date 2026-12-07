-- Prove2me | solution 1 for GlobalTheory.NegPair.params
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:47:36.19407+00:00
-- url     : https://prove2.me/submissions/7cc748cb-cc8c-46cf-b99f-876dddd43297

import Mathlib
import Definitions.hex_d5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NodeAgree
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_0a.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_9d.hex_eb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqExistsIffDsExists_9f0bd1a8d54ec461
import Definitions.hex_d7.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUniformRealThetaIntertwinerChainStep
import Definitions.hex_72.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsItWOfGlobIt
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_4d.hex_33.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealThetaIntertwinerAdjointIsRealThetaIntertwine
import Definitions.hex_32.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasInfExpIffHasInfQ
import Definitions.hex_39.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridColumnParametersNegatedDataARPair
import Theorems.hex_a7.hex_5d.Thm_GlobalTheory_NegPair_mem_desc
import Theorems.hex_ca.hex_42.Thm_GlobalTheory_NegPair_desc_pairwise
import Theorems.hex_49.hex_51.Thm_GlobalTheory_NegPair_desc_length
import Theorems.hex_76.hex_4a.Thm_GlobalTheory_NegPair_mem_lowS
import Theorems.hex_d1.hex_a7.Thm_GlobalTheory_NegPair_mem_highS
import Theorems.hex_9f.hex_07.Thm_GlobalTheory_NegPair_mem_negS
import Theorems.hex_6a.hex_80.Thm_GlobalTheory_NegPair_recon_left
import Theorems.hex_d6.hex_58.Thm_GlobalTheory_NegPair_recon_right
import Theorems.hex_15.hex_b5.Thm_GlobalTheory_NegPair_sLen_ge
import Theorems.hex_06.hex_bc.Thm_GlobalTheory_NegPair_gapQ
import Theorems.hex_0d.hex_92.Thm_GlobalTheory_NegPair_sLen_sub_one
import Theorems.hex_05.hex_24.Thm_GlobalTheory_NegPair_a_le_a
import Theorems.hex_67.hex_60.Thm_GlobalTheory_NegPair_cloudHalf_lt
import Theorems.hex_76.hex_d6.Thm_GlobalTheory_NegPair_cen_bounds
import Theorems.hex_91.hex_b0.Thm_GlobalTheory_NegPair_mem_next
import Theorems.hex_62.hex_b9.Thm_GlobalTheory_NegPair_sLen_odd
import Theorems.hex_c3.hex_62.Thm_GlobalTheory_NegPair_half_int
import Theorems.hex_d6.hex_e1.Thm_GlobalTheory_NegPair_high
import Theorems.hex_36.hex_8b.Thm_GlobalTheory_NegPair_low
import Theorems.hex_d4.hex_3e.Thm_GlobalTheory_NegPair_far
import Theorems.hex_be.hex_5b.Thm_GlobalTheory_NegPair_sep
import Theorems.hex_1c.hex_2c.Thm_GlobalTheory_NegPair_card_three
import Theorems.hex_91.hex_25.Thm_GlobalTheory_NegPair_card_parPi
import Theorems.hex_73.hex_be.Thm_GlobalTheory_NegPair_gapGt_ofBlocks
import Theorems.hex_5b.hex_42.Thm_GlobalTheory_NegPair_gapGe_ofBlocks
import Theorems.hex_a9.hex_5b.Thm_GlobalTheory_NegPair_abs_le_of_mem_block
import Theorems.hex_59.hex_f4.Thm_GlobalTheory_NegPair_coef_le
import Theorems.hex_7d.hex_42.Thm_GlobalTheory_NegPair_card_negS
import Theorems.hex_28.hex_40.Thm_Formalism_DivisionValues_GluingInclusion_sep
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_Capelli_polar_apply
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_69.hex_e8.Thm_GlobalTheory_EX_HostExP_imp
import Theorems.hex_89.hex_29.Thm_GlobalTheory_EX_HostExW_imp
import Theorems.hex_f4.hex_52.Thm_GlobalTheory_EX_KitExW_imp
import Theorems.hex_fa.hex_81.Thm_GlobalTheory_EX_KitEx_imp
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_ec.hex_f6.Thm_GlobalTheory_FockSeq_diag_apply
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_56.hex_cd.Thm_GlobalTheory_HermitianGauss_mem_pts
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_42.hex_35.Thm_GlobalTheory_IntegralAgainstMeasure_integralAgainstLinear_apply
import Theorems.hex_47.hex_11.Thm_GlobalTheory_IntegralAgainstMeasure_integralAgainst_apply
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_f8.hex_ef.Thm_GlobalTheory_JointHarm_length_negList
import Theorems.hex_aa.hex_08.Thm_GlobalTheory_JointHarm_length_posList
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_3c.hex_6b.Thm_GlobalTheory_ObjExCompare_Common_imp
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_67.hex_83.Thm_GlobalTheory_SignedHC_GridData_mem_cloudHalf
import Theorems.hex_59.hex_ff.Thm_GlobalTheory_SignedHC_GridData_mem_parPi
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_47.hex_1a.Thm_GlobalTheory_SphJet_formOf_apply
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
import Theorems.hex_09.hex_27.Thm_P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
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
attribute [local simp] GlobalTheory.Capelli.polar_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FockSeq.diag_apply
attribute [local simp] GlobalTheory.HermitianGauss.mem_pts
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IntegralAgainstMeasure.integralAgainstLinear_apply
attribute [local simp] GlobalTheory.IntegralAgainstMeasure.integralAgainst_apply
attribute [local simp] GlobalTheory.IsLatticeEmb.extend_apply
attribute [local simp] GlobalTheory.JointHarm.length_negList
attribute [local simp] GlobalTheory.JointHarm.length_posList
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.SkewModel.hypForm_apply
attribute [local simp] GlobalTheory.SphJet.formOf_apply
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.ChiGrid GlobalTheory.GridJoin
open scoped Pointwise TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Chain.RealIt GlobalTheory.PairLift
noncomputable section
open GlobalTheory GlobalTheory.NegPair
open GlobalTheory.Grid
namespace GlobalTheory.NegPair
theorem _root_.solution : ∀ (D : D7) (i : ℕ), i < D.R.m → ∀ τ : D.what₂.Tau, ∃ al be ga de : List ℚ,
    Formalism.MainNotions.SchurIrreducible.DataAR (GlobalTheory.Grid.sLen D - 1) al be ga de ∧
    GlobalTheory.Grid.parP D i τ = dualPar (signed (al ++ be) (ga ++ de) (-(GlobalTheory.Grid.cen D τ (D.R.m - i) : ℚ))) ∧
    GlobalTheory.Grid.parP D (i + 1) τ =
      dualPar (signed (al ++ block (GlobalTheory.Grid.sLen D - 1) ++ de) (ga ++ be) (-(GlobalTheory.Grid.cen D τ (D.R.m - i) : ℚ))) := by
  intro D i hi τ
  have hg := gapQ D
  have hs : (6 : ℚ) ≤ GlobalTheory.Grid.sLen D := by exact_mod_cast sLen_ge D
  have hN : (0 : ℚ) ≤ (GlobalTheory.Grid.bigN D : ℚ) ^ 3 := by positivity
  obtain ⟨hcl, hcu, hj1⟩ := cen_bounds D τ hi
  obtain ⟨q, hq⟩ := sLen_odd D
  have hne : ∀ p ∈ (GlobalTheory.Grid.grid D τ).parPi i, p.1 ≠ ((GlobalTheory.Grid.cen D τ (D.R.m - i) : ℤ) : ℚ) := fun p hp h => by
    have := far D τ hi hp
    rw [h, sub_self, abs_zero] at this
    linarith
  refine ⟨desc (lowS ((GlobalTheory.Grid.grid D τ).parPi i) ((GlobalTheory.Grid.cen D τ (D.R.m - i) : ℤ) : ℚ)),
    desc (highS ((GlobalTheory.Grid.grid D τ).parPi i) ((GlobalTheory.Grid.cen D τ (D.R.m - i) : ℤ) : ℚ)), [],
    desc (negS ((GlobalTheory.Grid.grid D τ).parPi i) ((GlobalTheory.Grid.cen D τ (D.R.m - i) : ℤ) : ℚ)), ?_,
    (recon_left _ _ hne).symm, (recon_right _ _ _ _ (mem_next D τ hi)).symm⟩
  set S := (GlobalTheory.Grid.grid D τ).parPi i with hS
  set c : ℚ := ((GlobalTheory.Grid.cen D τ (D.R.m - i) : ℤ) : ℚ) with hc

  have hlen : (desc (lowS S c)).length + (desc (highS S c)).length + ([] : List ℚ).length +
      (desc (negS S c)).length + (GlobalTheory.Grid.sLen D - 1) ≤ GlobalTheory.Grid.bigN D := by
    simp only [desc_length, List.length_nil, add_zero]
    have h1 := card_three S c
    have h2 : S.card ≤ D.R.m + D.R.k + i * (GlobalTheory.Grid.sLen D - 1) := card_parPi D τ i
    have h3 : i * (GlobalTheory.Grid.sLen D - 1) + (GlobalTheory.Grid.sLen D - 1) ≤ D.R.m * (GlobalTheory.Grid.sLen D - 1) := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
    have h4 : D.R.m * (GlobalTheory.Grid.sLen D - 1) + D.R.m ≤ D.R.m * (D.R.t + GlobalTheory.Grid.sLen D + 1) := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    unfold GlobalTheory.Grid.bigN
    omega
  have hM : ∀ M : ℕ, M ≤ GlobalTheory.Grid.bigN D → (M : ℚ) ^ 3 < (GlobalTheory.Grid.gap D : ℚ) / 2 - (GlobalTheory.Grid.sLen D : ℚ) / 2 := by
    intro M hMN
    have : (M : ℚ) ^ 3 ≤ (GlobalTheory.Grid.bigN D : ℚ) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hMN) 3
    linarith

  have hplus : ∀ y ∈ desc (lowS S c) ++ desc (highS S c), (c - y, true) ∈ S := by
    intro y hy
    simp only [List.mem_append, mem_desc, mem_lowS, mem_highS] at hy
    rcases hy with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
  have hminus : ∀ y ∈ [] ++ desc (negS S c), (c - y, false) ∈ S := by
    intro y hy
    simp only [List.nil_append, mem_desc, mem_negS] at hy
    exact hy
  have hent : ∀ y ∈ desc (lowS S c) ++ desc (highS S c) ++ [] ++ desc (negS S c), ∃ b, (c - y, b) ∈ S := by
    intro y hy
    rw [List.append_assoc] at hy
    rcases List.mem_append.1 hy with h | h
    · exact ⟨_, hplus y h⟩
    · exact ⟨_, hminus y h⟩
  have hsep : ∀ y ∈ desc (lowS S c) ++ desc (highS S c), ∀ y' ∈ [] ++ desc (negS S c),
      (GlobalTheory.Grid.gap D : ℚ) ≤ |y - y'| := by
    intro y hy y' hy'
    have := sep D τ hi (hplus y hy) (hminus y' hy')
    rwa [show c - y - (c - y') = y' - y by ring, abs_sub_comm] at this
  refine ⟨⟨?_, ?_, desc_pairwise _, desc_pairwise _, List.Pairwise.nil, desc_pairwise _, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · have := sLen_ge D; omega
  · have hv : (GlobalTheory.Grid.grid D τ).vHalf 2 ∈ (GlobalTheory.Grid.grid D τ).cloudHalf :=
      GlobalTheory.SignedHC.GridData.mem_cloudHalf.2 ⟨2, le_rfl, (GlobalTheory.Grid.grid D τ).two_le_k, rfl⟩
    have hvS : ((GlobalTheory.Grid.grid D τ).vHalf 2, true) ∈ S :=
      GlobalTheory.SignedHC.GridData.mem_parPi.2 (Or.inr (Or.inl ⟨hv, rfl⟩))
    have h1 := cloudHalf_lt D τ hv
    have h3 := a_le_a D τ (show D.R.m - i ≤ D.R.m by omega)
    have hmem : c - (GlobalTheory.Grid.grid D τ).vHalf 2 ∈ lowS S c :=
      mem_lowS.2 ⟨by rwa [sub_sub_cancel], by
        have : (0 : ℚ) ≤ GlobalTheory.Grid.gap D := Nat.cast_nonneg _
        linarith⟩
    have := Finset.card_pos.2 ⟨_, hmem⟩
    simp only [desc_length, List.length_nil]
    omega
  ·
    have nd : ∀ T, (desc T).Nodup := fun T => (desc_pairwise T).imp fun h => h.ne'
    rw [List.append_nil]
    refine List.Nodup.append (List.Nodup.append (nd _) (nd _) ?_) (nd _) ?_
    · intro y h1 h2
      rw [mem_desc, mem_lowS] at h1
      rw [mem_desc, mem_highS] at h2
      linarith [h1.2, h2.2]
    · intro y h1 h2
      have := hsep y h1 y (by simpa using h2)
      rw [sub_self, abs_zero] at this
      have : (0 : ℚ) ≤ GlobalTheory.Grid.gap D := Nat.cast_nonneg _
      linarith
  · intro e he
    rw [List.append_nil, mem_desc, mem_lowS] at he
    linarith [he.2]
  · intro e he
    rcases List.mem_append.1 he with h | h
    · rw [mem_desc, mem_highS] at h
      linarith [h.2]
    · rw [mem_desc, mem_negS] at h
      rcases lt_or_gt_of_ne (hne _ h) with h' | h'
      · have := (low D τ hi h h').2
        simp at this
      · simp only at h'
        linarith
  · intro e he
    obtain ⟨b, hb⟩ := hent e he
    obtain ⟨z, hz⟩ := half_int D τ hb
    simp only at hz
    refine ⟨GlobalTheory.Grid.cen D τ (D.R.m - i) - z - q - 4, ?_⟩
    rw [sLen_sub_one, hq]
    push_cast
    rw [hc] at hz
    linarith
  · intro e he
    obtain ⟨b, hb⟩ := hent e he
    have := far D τ hi hb
    rw [← hc, sub_sub_cancel] at this
    rw [sLen_sub_one]
    linarith
  ·
    apply gapGt_ofBlocks (by simp) (by simp)
    intro y hy y' hy'
    have h1 := hsep y hy y' hy'
    have h2 := hM _ hlen
    have h3 : ((((desc (lowS S c)).length + (desc (highS S c)).length + ([] : List ℚ).length +
        (desc (negS S c)).length + (GlobalTheory.Grid.sLen D - 1) : ℕ) : ℚ)) ^ 3 < |y - y'| := by linarith
    exact_mod_cast h3
  ·
    apply gapGt_ofBlocks (by simp [block]; omega) (by simp)
    intro y hy y' hy'
    have h2 := hM _ hlen
    suffices h : (GlobalTheory.Grid.gap D : ℚ) / 2 - (GlobalTheory.Grid.sLen D : ℚ) / 2 ≤ |y - y'| by
      have h3 : ((((desc (lowS S c)).length + (desc (highS S c)).length + ([] : List ℚ).length +
          (desc (negS S c)).length + (GlobalTheory.Grid.sLen D - 1) : ℕ) : ℚ)) ^ 3 < |y - y'| := by linarith
      exact_mod_cast h3
    rw [List.nil_append, mem_desc, mem_highS] at hy'
    obtain ⟨l, hl, -, -, hal⟩ := high D τ hi hy'.1 hy'.2
    simp only at hal
    rcases List.mem_append.1 hy with h | h
    · rcases List.mem_append.1 h with h | h
      · rw [mem_desc, mem_lowS] at h
        have := (low D τ hi h.1 h.2).1
        simp only at this
        rw [abs_of_nonneg (by linarith)]
        linarith
      · have := abs_le_of_mem_block h
        rw [sLen_sub_one] at this
        rw [abs_le] at this
        rw [abs_of_nonneg (by linarith)]
        linarith
    · rw [mem_desc, mem_negS] at h
      have := sep D τ hi hy'.1 h
      rw [show c - y' - (c - y) = y - y' by ring] at this
      linarith
  ·
    apply gapGe_ofBlocks (by simp) (by simp)
    intro y hy y' hy'
    have h1 := hsep y hy y' hy'
    have hc1 := coef_le D (n := (desc (lowS S c)).length + (desc (highS S c)).length + ([] : List ℚ).length +
        (desc (negS S c)).length)
      (q0 := min ((desc (lowS S c)).length + (desc (highS S c)).length) (([] : List ℚ).length + (desc (negS S c)).length))
      (by omega) (by
        have : (negS S c).card ≤ D.R.m - i := card_negS D τ hi
        simp only [desc_length, List.length_nil, zero_add]
        omega)
    have h2 : ((GlobalTheory.Grid.bigN D : ℚ) : ℝ) ^ 3 * 2 < ((GlobalTheory.Grid.gap D : ℚ) : ℝ) := by
      have : (GlobalTheory.Grid.bigN D : ℚ) ^ 3 * 2 < (GlobalTheory.Grid.gap D : ℚ) := by linarith
      exact_mod_cast this
    have h3 : (((GlobalTheory.Grid.gap D : ℚ)) : ℝ) ≤ |((y - y' : ℚ) : ℝ)| := by
      rw [← Rat.cast_abs]; exact_mod_cast h1
    push_cast at h2 h3 hc1 ⊢
    linarith
end GlobalTheory.NegPair
