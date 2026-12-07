-- Prove2me | solution 2 for GlobalTheory.CompactFockAction.compactFockAll
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:08:56.640725+00:00
-- url     : https://prove2.me/submissions/4d1abeea-b918-42f8-b86b-34f86bad0906

import Mathlib
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_86.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumRealPlacesFockVacuumCharacterStatement
import Definitions.hex_97.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumCharacterPositiveDefiniteSource
import Definitions.hex_9c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialVectorMaximalCompactBasisSubstitut
import Definitions.hex_8f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialVectorChangeOrthonormalBasesSubst
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_84.hex_63.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PureTensorLIntertwine
import Definitions.hex_5e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAlgebraMapOfSigRFixed
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmPureTensorOOfFinite
import Definitions.hex_f9.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactSubgroupsActOnFockVectorsAllSignatures
import Theorems.hex_e4.hex_c5.Thm_GlobalTheory_CompactFockAction_det_eq_signBlockDeterminant_mul_of_isSignBlockMatrix
import Theorems.hex_4a.hex_66.Thm_GlobalTheory_CompactFockAction_signBlockDeterminant_mul_eq_one_of_mul_eq_one
import Theorems.hex_fa.hex_96.Thm_GlobalTheory_CompactFockAction_detPlus_block
import Theorems.hex_10.hex_df.Thm_GlobalTheory_CompactFockAction_detPlus_conj
import Theorems.hex_4d.hex_ef.Thm_GlobalTheory_CompactFockAction_prod_bool
import Theorems.hex_26.hex_91.Thm_GlobalTheory_CompactFockAction_card_sign
import Theorems.hex_dd.hex_01.Thm_GlobalTheory_CompactFockAction_fr_mul_inv
import Theorems.hex_52.hex_56.Thm_GlobalTheory_CompactFockAction_inv_mul_fr
import Theorems.hex_3d.hex_ee.Thm_GlobalTheory_CompactFockAction_cart_isCartanInv
import Theorems.hex_d5.hex_b3.Thm_GlobalTheory_CompactFockAction_atPl_mem
import Theorems.hex_3f.hex_ef.Thm_GlobalTheory_CompactFockAction_compAt_elt
import Theorems.hex_4d.hex_9f.Thm_GlobalTheory_CompactFockAction_cart_comm
import Theorems.hex_4a.hex_6b.Thm_GlobalTheory_CompactFockAction_exp_twist_int
import Theorems.hex_62.hex_f7.Thm_GlobalTheory_CompactFockAction_exists_root_elt
import Theorems.hex_76.hex_ce.Thm_GlobalTheory_CompactFockAction_isBlock_of_mem
import Theorems.hex_69.hex_93.Thm_GlobalTheory_CompactFockAction_pureTensorO_move
import Theorems.hex_3a.hex_f8.Thm_GlobalTheory_CompactFockAction_detPlus_one_one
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
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_69.hex_d7.Thm_GlobalTheory_Chain_VacVec_cart_isCartanInv
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_6c.hex_41.Thm_GlobalTheory_FiniteFock_pureTensorO_smul
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_FockCompare_Rel_cart
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_56.hex_cd.Thm_GlobalTheory_HermitianGauss_mem_pts
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_0a.hex_fe.Thm_GlobalTheory_OrientedHeis_compAt_mt_mul_inv
import Theorems.hex_ed.hex_be.Thm_GlobalTheory_OrientedHeis_om_pureTensorO
import Theorems.hex_14.hex_5b.Thm_GlobalTheory_PointAtPlaceHom_atTau_mem
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_a2.hex_86.Thm_GlobalTheory_T_exists_unramifiedHeckeChar_halfExponent_restrict_quadratic
import Theorems.hex_24.hex_84.Thm_GlobalTheory_T_weilDatum_realPlaces_fockVacuum_character
import Theorems.hex_14.hex_5a.Thm_GlobalTheory_VacuumCharacter_hasInfExp_twist
import Theorems.hex_12.hex_b6.Thm_GlobalTheory_WeilVacMove_compAt_mt_mul_inv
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
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators GlobalTheory.WeilParts GlobalTheory.VacuumCharacter
open scoped TensorProduct Kronecker ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompactFockAction
variable {D : D7}
namespace GlobalTheory.CompactFockAction
theorem _root_.solution : ∀ D : D7, GlobalTheory.ChainFr.CompactFockAll D := by
  intro D V W A B θ ψ χS χT ω f τ aS aT hθ hW hS hT hf _
  obtain ⟨η, e1, e2, e3, e4⟩ := GlobalTheory.T.exists_unramifiedHeckeChar_halfExponent_restrict_quadratic D
  obtain ⟨cS, hcS⟩ := exp_twist_int hθ V hW.resS e3 hS (e2 τ)
  obtain ⟨cT, hcT⟩ := exp_twist_int hθ V hW.resT e3 hT (e2 τ)
  refine ⟨fun e => -cT - ((Finset.univ.filter fun i => B.ε τ i = e).card : ℕ),
    fun e => cS + ((Finset.univ.filter fun j => A.ε τ j = e).card : ℕ), fun j => ?_, fun i => ?_,
    fun h hh k hk P => ?_⟩
  · push_cast
    rw [card_sign, hcT, wtS]
    split_ifs <;> ring
  · push_cast
    rw [card_sign, hcS, wtT]
    split_ifs <;> ring
  obtain ⟨x, hx, hxv⟩ := exists_root_elt hθ A hh
  obtain ⟨y, hy, hyv⟩ := exists_root_elt hθ B hk
  have c1 : ∀ ρ, A.cart ρ * compAt θ ρ (Formalism.L2.Theta.mt V (A.elt θ τ h)) =
      compAt θ ρ (Formalism.L2.Theta.mt V (A.elt θ τ h)) * A.cart ρ := fun ρ => by
    rw [compAt_elt A hθ hh]; exact cart_comm A (atPl_mem A hh ρ)
  have c2 : ∀ ρ, B.cart ρ * compAt θ ρ (Formalism.L2.Theta.mt W (B.elt θ τ k)) =
      compAt θ ρ (Formalism.L2.Theta.mt W (B.elt θ τ k)) * B.cart ρ := fun ρ => by
    rw [compAt_elt B hθ hk]; exact cart_comm B (atPl_mem B hk ρ)
  have hvac := GlobalTheory.T.weilDatum_realPlaces_fockVacuum_character D ψ hW.std V W θ hθ χS χT ω η ⟨e1, e4, e3, e2⟩ hW A.cart B.cart (cart_isCartanInv A)
    (cart_isCartanInv B) (A.elt θ τ h) (GlobalTheory.PointAtPlaceHom.atTau_mem V τ _) (B.elt θ τ k)
    (GlobalTheory.PointAtPlaceHom.atTau_mem W τ _) c1 c2 x y hx hy f hf.1 hf.2
  have hmove := (GlobalTheory.OrientedHeis.om_pureTensorO D ψ θ V W χS χT ω hW hθ A.cart A.cart A.onb
    (fun ρ => A.onb ρ * atPl τ h ρ) B.cart B.cart B.onb (fun ρ => B.onb ρ * atPl τ k ρ) (A.elt θ τ h) (B.elt θ τ k)
    c1 c2
    (fun ρ => by rw [compAt_elt A hθ hh, Fr.onb, Matrix.mul_assoc, fr_mul_inv, Matrix.mul_one])
    (fun ρ => by rw [compAt_elt B hθ hk, Fr.onb, Matrix.mul_assoc, fr_mul_inv, Matrix.mul_one]) f hf.1 P).2
  refine hmove.trans ?_
  rw [hvac, GlobalTheory.FiniteFock.pureTensorO_smul, pureTensorO_move A B hW.std hθ hh hk hf.1]
  congr 1
  have hinv : ∀ ρ, compAt θ ρ (Formalism.L2.Theta.mt V (A.elt θ τ h)⁻¹) = (A.fr ρ)⁻¹ * (atPl τ h ρ)ᴴ * A.fr ρ := fun ρ => by
    have h1 := GlobalTheory.OrientedHeis.compAt_mt_mul_inv (θ := θ) ρ (A.elt θ τ h)
    rw [compAt_elt A hθ hh] at h1
    rw [← Matrix.inv_eq_right_inv h1]
    refine Matrix.inv_eq_right_inv ?_
    have h2 : atPl τ h ρ * (atPl τ h ρ)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 (atPl_mem A hh ρ).1
    calc _ = (A.fr ρ)⁻¹ * (atPl τ h ρ * (A.fr ρ * (A.fr ρ)⁻¹) * (atPl τ h ρ)ᴴ) * A.fr ρ := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [fr_mul_inv, Matrix.mul_one, h2, Matrix.mul_one, inv_mul_fr]
  have hdp : ∀ ρ, detPlus (A.cart ρ) (B.cart ρ) (compAt θ ρ (Formalism.L2.Theta.mt V (A.elt θ τ h)⁻¹))
      (compAt θ ρ (Formalism.L2.Theta.mt W (B.elt θ τ k))) =
      detPlus (Formalism.REAL.Jm (A.ε ρ)) (Formalism.REAL.Jm (B.ε ρ)) (atPl τ h ρ)ᴴ (atPl τ k ρ) := fun ρ => by
    rw [hinv, compAt_elt B hθ hk]
    exact detPlus_conj (fr_mul_inv A ρ) (fr_mul_inv B ρ) _ _ _ _
  have bh := isBlock_of_mem hh
  have bk := isBlock_of_mem hk
  have bh' : IsBlock (A.ε τ) hᴴ := fun i j e => by rw [Matrix.conjTranspose_apply, bh j i e.symm, star_zero]
  have ih := fun e => signBlockDeterminant_mul_eq_one_of_mul_eq_one e bh (show h * hᴴ = 1 from Matrix.mem_unitaryGroup_iff.1 hh.1)
  have ik := fun e => signBlockDeterminant_mul_eq_one_of_mul_eq_one e bk (show k * kᴴ = 1 from Matrix.mem_unitaryGroup_iff.1 hk.1)
  simp only [hdp]
  rw [Finset.prod_eq_single τ (fun ρ _ e => by
      rw [atPl, atPl, if_neg e, if_neg e, Matrix.conjTranspose_one, detPlus_one_one]) (by simp),
    atPl, atPl, if_pos rfl, if_pos rfl, detPlus_block bh' bk, prod_bool _ fun e => signBlockDeterminant (A.ε τ) e hᴴ,
    prod_bool _ fun e => signBlockDeterminant (B.ε τ) e k, Circle.coe_mul, Circle.coe_inv,
    hxv _ cT (by rw [hcT]; exact hasInfExp_twist hT (e2 τ) _),
    hyv _ cS (by rw [hcS]; exact hasInfExp_twist hS (e2 τ) _), det_eq_signBlockDeterminant_mul_of_isSignBlockMatrix bh, det_eq_signBlockDeterminant_mul_of_isSignBlockMatrix bk,
    eq_inv_of_mul_eq_one_right (ih true), eq_inv_of_mul_eq_one_right (ih false)]
  have n1 := left_ne_zero_of_mul_eq_one (ih true)
  have n2 := left_ne_zero_of_mul_eq_one (ih false)
  have n3 := left_ne_zero_of_mul_eq_one (ik true)
  have n4 := left_ne_zero_of_mul_eq_one (ik false)
  simp only [zpow_sub₀ n1, zpow_sub₀ n2, zpow_add₀ n3, zpow_add₀ n4, mul_zpow, zpow_natCast, _root_.zpow_neg, inv_pow,
    mul_inv, div_eq_mul_inv]
  ring
end GlobalTheory.CompactFockAction
