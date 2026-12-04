-- Prove2me | solution 1 for GlobalTheory.FockIsometry.ipO_pureTensorO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T14:09:41.328228+00:00
-- url     : https://prove2.me/submissions/617995cc-7ed6-4784-8143-b81d0990db54

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_c8.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VacuumFockOfThetaSquareIntegrable
import Definitions.hex_96.hex_82.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsInnerEqFockInnerProductMulNorm
import Theorems.hex_89.hex_80.Thm_GlobalTheory_FockIsometry_commScalar_unitMap
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_bf.hex_92.Thm_GlobalTheory_FockIndep_aPlus_add
import Theorems.hex_c8.hex_a3.Thm_GlobalTheory_FockIndep_aPlus_eq
import Theorems.hex_4b.hex_ac.Thm_GlobalTheory_FockIndep_aPlus_smul
import Theorems.hex_f2.hex_5a.Thm_GlobalTheory_FockIndep_aPlus_theta
import Theorems.hex_24.hex_22.Thm_GlobalTheory_FockIndep_annih_aPlus
import Theorems.hex_79.hex_4b.Thm_GlobalTheory_FockIndep_annih_add
import Theorems.hex_d6.hex_9d.Thm_GlobalTheory_FockIndep_annih_smul
import Theorems.hex_97.hex_e3.Thm_GlobalTheory_FockIndep_annih_theta
import Theorems.hex_7c.hex_55.Thm_GlobalTheory_FockVecInj_cplxO_unitMap
import Theorems.hex_a1.hex_00.Thm_GlobalTheory_Grow_IsQuotIntL1_left
import Theorems.hex_83.hex_27.Thm_GlobalTheory_Grow_RapidDec_left
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_82.hex_47.Thm_GlobalTheory_OrientedHeis_theta_smul
import Theorems.hex_04.hex_9f.Thm_GlobalTheory_OrientedRealForm_realPlace_imaginaryGenerator_re_eq_zero
import Theorems.hex_48.hex_39.Thm_GlobalTheory_RealSymplForm_realPlace_imaginaryGenerator_re_eq_zero
import Theorems.hex_f0.hex_28.Thm_GlobalTheory_Size_ipO_add_left
import Theorems.hex_94.hex_57.Thm_GlobalTheory_Size_ipO_add_right
import Theorems.hex_93.hex_ea.Thm_GlobalTheory_Size_ipO_self
import Theorems.hex_47.hex_37.Thm_GlobalTheory_Size_ipO_smul_left
import Theorems.hex_39.hex_31.Thm_GlobalTheory_Size_ipO_smul_right
import Theorems.hex_9a.hex_d0.Thm_GlobalTheory_ThetaSquare_commScalar_eq
import Theorems.hex_80.hex_0d.Thm_GlobalTheory_ThetaSquare_derSkew
import Theorems.hex_0a.hex_46.Thm_GlobalTheory_VacuumFockLaws_fockScale_ne
import Theorems.hex_ae.hex_26.Thm_GlobalTheory_VacuumFockLaws_fockScale_sq
import Theorems.hex_02.hex_ca.Thm_GlobalTheory_VacuumFockLaws_fock_of_ccr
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
import Theorems.hex_d2.hex_4e.Thm_P2M_GlobalTheory_FockIndep_aPlus_comm__72108ed4389e
import Theorems.hex_35.hex_d3.Thm_P2M_GlobalTheory_Grow_ModGrowth__left_ad4ff7802fa8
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
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_4c.hex_1b.Thm_Reformulated_AutPerF_Ainf_theta_smul
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_4e.hex_96.Thm_Reformulated_AutPerF_BdRPlus_theta_smul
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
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


section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.FockIsometry
open Complex GlobalTheory.IndefiniteRowSideFullHecke.HermitianSymplecticScalars GlobalTheory.VacuumFockLaws
open scoped Classical ComplexConjugate
variable {D : D7} {V W : HSp D}
private theorem omDir_smul_unitMap_unitMap_eq_ite {S T : HSp D} {BS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ}
    {BT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ} {εS : D.what₂.Tau → Fin S.rank → ℝ}
    {εT : D.what₂.Tau → Fin T.rank → ℝ} (hεS : ∀ τ a, εS τ a = 1 ∨ εS τ a = -1)
    (hBS : ∀ τ, (BS τ)ᴴ * gramAt D S τ * BS τ = diagonal fun a => (εS τ a : ℂ))
    (hBT : ∀ τ, (BT τ)ᴴ * gramAt D T τ * BT τ = diagonal fun a => (εT τ a : ℂ))
    (c : ℂ) (k l : FVar D T.rank S.rank) :
    GlobalTheory.FockIndep.omDir S T k.1 (c • unitMap (BS k.1) (BT k.1) k.2.1 k.2.2) l.1
                 (unitMap (BS l.1) (BT l.1) l.2.1 l.2.2) =
      if k = l then 2 * (tauE D k.1 D.host.xi0 * (c * ((εT k.1 k.2.1 * εS k.1 k.2.2 : ℝ) : ℂ))).re else 0 := by
  have h := commScalar_unitMap (B := BS) (B' := BT) hεS hBS hBT c 1 k l
  rw [GlobalTheory.ThetaSquare.commScalar_eq, one_smul, map_one, mul_one] at h
  have h2 : (-(2 * (Real.pi : ℂ) * I)) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  split_ifs at h ⊢ with hkl
  · exact_mod_cast mul_left_cancel₀ h2 h
  · exact_mod_cast mul_left_cancel₀ h2 (h.trans (mul_zero _).symm)
private theorem scal_lemma_2 {S T : HSp D} {sS BS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ}
    {sT BT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ} {εS : D.what₂.Tau → Fin S.rank → ℝ}
    {εT : D.what₂.Tau → Fin T.rank → ℝ} (hεS : ∀ τ a, εS τ a = 1 ∨ εS τ a = -1)
    (hεT : ∀ τ a, εT τ a = 1 ∨ εT τ a = -1)
    (hBS : ∀ τ, (BS τ)ᴴ * gramAt D S τ * BS τ = diagonal fun a => (εS τ a : ℂ))
    (hBT : ∀ τ, (BT τ)ᴴ * gramAt D T τ * BT τ = diagonal fun a => (εT τ a : ℂ))
    (hsS : ∀ τ, sS τ * BS τ = BS τ * diagonal fun a => (εS τ a : ℂ))
    (hsT : ∀ τ, sT τ * BT τ = BT τ * diagonal fun a => (εT τ a : ℂ))
    (hdet : ∀ τ, IsUnit (BS τ).det) (k l : FVar D T.rank S.rank) :
    (-(fockScale D k.1 : ℂ)⁻¹) * ((fockScale D l.1 : ℂ)⁻¹ * (-(4 * (Real.pi : ℂ) * I) *
      ((GlobalTheory.FockIndep.omDir S T k.1 (unitMap (BS k.1) (BT k.1) k.2.1 k.2.2) l.1
          (unitMap (BS l.1) (BT l.1) l.2.1 l.2.2) : ℝ) +
        I * (GlobalTheory.FockIndep.omDir S T k.1 (cplxO (sS k.1) (sT k.1) (unitMap (BS k.1) (BT k.1) k.2.1 k.2.2)) l.1
          (unitMap (BS l.1) (BT l.1) l.2.1 l.2.2) : ℝ)))) = if k = l then 1 else 0 := by
  have e1 := omDir_smul_unitMap_unitMap_eq_ite hεS hBS hBT 1 k l
  rw [one_smul] at e1
  have e2 := omDir_smul_unitMap_unitMap_eq_ite hεS hBS hBT (I * ((εT k.1 k.2.1 : ℂ) * (εS k.1 k.2.2 : ℂ))) k l
  have hc := GlobalTheory.FockVecInj.cplxO_unitMap (hdet k.1) (hsS k.1) (hsT k.1) k.2.1 k.2.2
  rw [← hc] at e2
  rw [e1, e2]
  split_ifs with hkl
  · subst hkl
    have hx := GlobalTheory.OrientedRealForm.realPlace_imaginaryGenerator_re_eq_zero (D := D) k.1
    have hs := GlobalTheory.VacuumFockLaws.fockScale_sq (D := D) k.1
    have hne := GlobalTheory.VacuumFockLaws.fockScale_ne (D := D) k.1
    have hab : ((εT k.1 k.2.1 : ℂ) * (εS k.1 k.2.2 : ℂ)) * ((εT k.1 k.2.1 : ℂ) * (εS k.1 k.2.2 : ℂ)) = 1 := by
      rcases hεT k.1 k.2.1 with h | h <;> rcases hεS k.1 k.2.2 with h' | h' <;> simp [h, h']
    have r1 : (tauE D k.1 D.host.xi0 * (1 * ((εT k.1 k.2.1 * εS k.1 k.2.2 : ℝ) : ℂ))).re = 0 := by
      simp [Complex.mul_re, hx]
    have r2 : (tauE D k.1 D.host.xi0 * (I * ((εT k.1 k.2.1 : ℂ) * (εS k.1 k.2.2 : ℂ)) *
        ((εT k.1 k.2.1 * εS k.1 k.2.2 : ℝ) : ℂ))).re = -(tauE D k.1 D.host.xi0).im := by
      have hI : I * ((εT k.1 k.2.1 : ℂ) * (εS k.1 k.2.2 : ℂ)) * ((εT k.1 k.2.1 * εS k.1 k.2.2 : ℝ) : ℂ) = I := by
        push_cast
        linear_combination I * hab
      rw [hI]
      simp [Complex.mul_re]
    rw [r1, r2]
    push_cast
    field_simp
    linear_combination (-1 : ℂ) * hs + (-(8 * (Real.pi : ℂ) * ((tauE D k.1 D.host.xi0).im : ℂ))) * Complex.I_sq
  · simp
end GlobalTheory.FockIsometry
end

set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FockIsometry
open Complex GlobalTheory.IndefiniteRowSideFullHecke.HermitianSymplecticScalars GlobalTheory.VacuumFockLaws
open scoped Classical ComplexConjugate
variable {D : D7} {V W : HSp D}
namespace GlobalTheory.FockIsometry
theorem _root_.solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (S T : HSp D), IsStdChar D ψ (-1) → IsInfFam θ → ∀ (sS BS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ) (sT BT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ) (pS pT : D.what₂.Tau → ℕ), (∀ ρ, pS ρ ≤ S.rank) → (∀ ρ, pT ρ ≤ T.rank) → (∀ ρ, IsCartanInv (gramAt D S ρ) (sS ρ)) → (∀ ρ, IsCartanInv (gramAt D T ρ) (sT ρ)) → (∀ ρ, IsONBasis (gramAt D S ρ) (sS ρ) (BS ρ) (pS ρ)) → (∀ ρ, IsONBasis (gramAt D T ρ) (sT ρ) (BT ρ) (pT ρ)) → ∀ f, IsThetaFunO ψ S T f → (∀ ρ, IsFockVacAt (heisO ψ S T) θ ρ (cplxO (sS ρ) (sT ρ)) f) → ∀ (μ : Measure (WO S T)) (𝓕 : Set (WO S T)), IsCovolOne (ratL T S) μ 𝓕 → ∀ P Q, ipO μ 𝓕 (pureTensorO ψ θ S T sS sT BS BT f P) (pureTensorO ψ θ S T sS sT BS BT f Q) = fockIp P Q * (nrm2 μ 𝓕 f : ℂ) := by
  intro D ψ θ S T hψ hθ sS BS sT BT pS pT _ _ hcS hcT hoS hoT f hf hvac μ 𝓕 hcov P Q
  obtain ⟨hHaar, hFD, -⟩ := hcov
  have hoS' : ∀ ρ, ∃ ε : Fin S.rank → ℝ, (∀ a, ε a = 1 ∧ (a : ℕ) < pS ρ ∨ ε a = -1 ∧ pS ρ ≤ (a : ℕ)) ∧
      ((BS ρ)ᴴ * gramAt D S ρ * BS ρ = diagonal fun a => (ε a : ℂ)) ∧
      sS ρ * BS ρ = BS ρ * diagonal fun a => (ε a : ℂ) := hoS
  have hoT' : ∀ ρ, ∃ ε : Fin T.rank → ℝ, (∀ a, ε a = 1 ∧ (a : ℕ) < pT ρ ∨ ε a = -1 ∧ pT ρ ≤ (a : ℕ)) ∧
      ((BT ρ)ᴴ * gramAt D T ρ * BT ρ = diagonal fun a => (ε a : ℂ)) ∧
      sT ρ * BT ρ = BT ρ * diagonal fun a => (ε a : ℂ) := hoT
  choose εS hεS using hoS'
  choose εT hεT using hoT'
  have hεS1 : ∀ ρ a, εS ρ a = 1 ∨ εS ρ a = -1 := fun ρ a => ((hεS ρ).1 a).imp And.left And.left
  have hεT1 : ∀ ρ a, εT ρ a = 1 ∨ εT ρ a = -1 := fun ρ a => ((hεT ρ).1 a).imp And.left And.left
  have hdet : ∀ ρ, IsUnit (BS ρ).det := by
    intro ρ
    rw [isUnit_iff_ne_zero]
    intro h0
    have hd := congrArg Matrix.det (hεS ρ).2.1
    rw [Matrix.det_mul, Matrix.det_mul, h0, mul_zero, Matrix.det_diagonal] at hd
    refine (Finset.prod_ne_zero_iff.mpr fun a _ => ?_) hd.symm
    rcases hεS1 ρ a with h | h <;> simp [h]

  let a : FVar D T.rank S.rank → Module.End ℂ (thetaSub S T ψ) := fun k =>
    { toFun := fun g => ⟨aPlus (heisO ψ S T) θ k.1 (cplxO (sS k.1) (sT k.1)) (unitMap (BS k.1) (BT k.1) k.2.1 k.2.2) g,
        GlobalTheory.FockIndep.aPlus_theta hψ hθ k.1 (cplxO (sS k.1) (sT k.1)) (unitMap (BS k.1) (BT k.1) k.2.1 k.2.2) g.2⟩
      map_add' := fun g g' => Subtype.ext (GlobalTheory.FockIndep.aPlus_add hψ hθ k.1 (cplxO (sS k.1) (sT k.1))
        (unitMap (BS k.1) (BT k.1) k.2.1 k.2.2) g.2 g'.2)
      map_smul' := fun c g => Subtype.ext (GlobalTheory.FockIndep.aPlus_smul hψ hθ k.1 (cplxO (sS k.1) (sT k.1))
        (unitMap (BS k.1) (BT k.1) k.2.1 k.2.2) c g.2) }
  let e : FVar D T.rank S.rank → Module.End ℂ (thetaSub S T ψ) := fun k =>
    { toFun := fun g => ⟨annih (heisO ψ S T) θ k.1 (cplxO (sS k.1) (sT k.1)) (unitMap (BS k.1) (BT k.1) k.2.1 k.2.2) g,
        GlobalTheory.FockIndep.annih_theta hψ hθ k.1 (cplxO (sS k.1) (sT k.1)) (unitMap (BS k.1) (BT k.1) k.2.1 k.2.2) g.2⟩
      map_add' := fun g g' => Subtype.ext (GlobalTheory.FockIndep.annih_add hψ hθ k.1 (cplxO (sS k.1) (sT k.1))
        (unitMap (BS k.1) (BT k.1) k.2.1 k.2.2) g.2 g'.2)
      map_smul' := fun c g => Subtype.ext (GlobalTheory.FockIndep.annih_smul hψ hθ k.1 (cplxO (sS k.1) (sT k.1))
        (unitMap (BS k.1) (BT k.1) k.2.1 k.2.2) c g.2) }
  let b : FVar D T.rank S.rank → Module.End ℂ (thetaSub S T ψ) := fun k => (-(fockScale D k.1 : ℂ)⁻¹) • e k
  have haa : ∀ i j g, a i (a j g) = a j (a i g) := fun i j g => Subtype.ext
    (GlobalTheory.FockIndep.aPlus_comm' (hψ := hψ) (hθ := hθ) (hS := hcS) (hT := hcT) (τ := i.1)
      (z := unitMap (BS i.1) (BT i.1) i.2.1 i.2.2) (τ' := j.1) (z' := unitMap (BS j.1) (BT j.1) j.2.1 j.2.2) (hf := g.2))
  have hba : ∀ i j g, b i (a j g) = a j (b i g) + (if i = j then (1 : ℂ) else 0) • g := by
    intro i j g
    apply Subtype.ext
    have hg : IsThetaFunO ψ S T g := g.2
    have hag := GlobalTheory.FockIndep.annih_theta hψ hθ i.1 (cplxO (sS i.1) (sT i.1)) (unitMap (BS i.1) (BT i.1) i.2.1 i.2.2) hg
    change (-(fockScale D i.1 : ℂ)⁻¹) • annih (heisO ψ S T) θ i.1 (cplxO (sS i.1) (sT i.1))
        (unitMap (BS i.1) (BT i.1) i.2.1 i.2.2) (aPlus (heisO ψ S T) θ j.1 (cplxO (sS j.1) (sT j.1))
          (unitMap (BS j.1) (BT j.1) j.2.1 j.2.2) g) =
      aPlus (heisO ψ S T) θ j.1 (cplxO (sS j.1) (sT j.1)) (unitMap (BS j.1) (BT j.1) j.2.1 j.2.2)
        ((-(fockScale D i.1 : ℂ)⁻¹) • annih (heisO ψ S T) θ i.1 (cplxO (sS i.1) (sT i.1))
          (unitMap (BS i.1) (BT i.1) i.2.1 i.2.2) g) + (if i = j then (1 : ℂ) else 0) • (g : WO S T → ℂ)
    rw [GlobalTheory.FockIndep.annih_aPlus (hψ := hψ) (hθ := hθ) (hS := hcS) (hT := hcT) (hf := hg),
      GlobalTheory.FockIndep.aPlus_smul hψ hθ j.1 (cplxO (sS j.1) (sT j.1)) (unitMap (BS j.1) (BT j.1) j.2.1 j.2.2) _ hag,
      smul_add, smul_smul, scal_lemma_2 hεS1 hεT1 (fun ρ => (hεS ρ).2.1) (fun ρ => (hεT ρ).2.1) (fun ρ => (hεS ρ).2.2)
        (fun ρ => (hεT ρ).2.2) hdet i j]
  have hvac' : ∀ i, b i ⟨f, hf⟩ = 0 := fun i => Subtype.ext (by
    change (-(fockScale D i.1 : ℂ)⁻¹) • annih (heisO ψ S T) θ i.1 (cplxO (sS i.1) (sT i.1))
      (unitMap (BS i.1) (BT i.1) i.2.1 i.2.2) f = 0
    rw [hvac i.1 (unitMap (BS i.1) (BT i.1) i.2.1 i.2.2), smul_zero])
  obtain ⟨hmem, hip⟩ := fock_of_ccr (thetaSub S T ψ) (aPlusAll (heisO ψ S T) θ (fun τ => cplxO (sS τ) (sT τ)) BS BT)
    a b (fun _ _ => rfl) haa (fun i j g => by convert hba i j g) ⟨f, hf⟩ hvac'

  have thd : ∀ τ z (x : WO S T → ℂ), IsThetaFunO ψ S T x →
      IsThetaFunO ψ S T (Formalism.IndefR.Datum.dRho (heisO ψ S T) θ τ z x) :=
    fun τ z x hx => (GlobalTheory.ThetaSquare.derSkew hψ hθ τ z).2.1 x hx
  have sk : ∀ τ z (x y : WO S T → ℂ), IsThetaFunO ψ S T x → IsThetaFunO ψ S T y →
      GlobalTheory.Ker.ipO μ 𝓕 (Formalism.IndefR.Datum.dRho (heisO ψ S T) θ τ z x) y =
        -GlobalTheory.Ker.ipO μ 𝓕 x (Formalism.IndefR.Datum.dRho (heisO ψ S T) θ τ z y) :=
    fun τ z x y hx hy => (GlobalTheory.ThetaSquare.derSkew hψ hθ τ z).2.2 μ 𝓕 hHaar hFD x y hx hy
  have hann : ∀ τ z (g : WO S T → ℂ), annih (heisO ψ S T) θ τ (cplxO (sS τ) (sT τ)) z g =
      Formalism.IndefR.Datum.dRho (heisO ψ S T) θ τ z g +
        I • Formalism.IndefR.Datum.dRho (heisO ψ S T) θ τ (cplxO (sS τ) (sT τ) z) g := fun _ _ _ => rfl
  have hconj : ∀ τ, starRingEnd ℂ (-(fockScale D τ : ℂ)⁻¹) = -(fockScale D τ : ℂ)⁻¹ := fun τ => by
    rw [map_neg, map_inv₀, Complex.conj_ofReal]
  have hadj1 : ∀ i (x y : thetaSub S T ψ), GlobalTheory.Ker.ipO μ 𝓕 (a i x) y = GlobalTheory.Ker.ipO μ 𝓕 x (b i y) := by
    intro i x y
    have hx : IsThetaFunO ψ S T x := x.2
    have hy : IsThetaFunO ψ S T y := y.2
    change GlobalTheory.Ker.ipO μ 𝓕 (aPlus (heisO ψ S T) θ i.1 (cplxO (sS i.1) (sT i.1))
        (unitMap (BS i.1) (BT i.1) i.2.1 i.2.2) x) y =
      GlobalTheory.Ker.ipO μ 𝓕 x ((-(fockScale D i.1 : ℂ)⁻¹) • annih (heisO ψ S T) θ i.1 (cplxO (sS i.1) (sT i.1))
        (unitMap (BS i.1) (BT i.1) i.2.1 i.2.2) y)
    rw [GlobalTheory.FockIndep.aPlus_eq, hann, GlobalTheory.Size.ipO_smul_left,
      GlobalTheory.Size.ipO_add_left hψ hHaar hFD (thd _ _ _ hx) (GlobalTheory.OrientedHeis.theta_smul _ (thd _ _ _ hx)) hy,
      GlobalTheory.Size.ipO_smul_left, sk _ _ _ _ hx hy, sk _ _ _ _ hx hy, GlobalTheory.Size.ipO_smul_right,
      GlobalTheory.Size.ipO_add_right hψ hHaar hFD hx (thd _ _ _ hy) (GlobalTheory.OrientedHeis.theta_smul _ (thd _ _ _ hy)),
      GlobalTheory.Size.ipO_smul_right, hconj, Complex.conj_I]
    ring
  have hadj2 : ∀ i (x y : thetaSub S T ψ), GlobalTheory.Ker.ipO μ 𝓕 x (a i y) = GlobalTheory.Ker.ipO μ 𝓕 (b i x) y := by
    intro i x y
    have hx : IsThetaFunO ψ S T x := x.2
    have hy : IsThetaFunO ψ S T y := y.2
    change GlobalTheory.Ker.ipO μ 𝓕 x (aPlus (heisO ψ S T) θ i.1 (cplxO (sS i.1) (sT i.1))
        (unitMap (BS i.1) (BT i.1) i.2.1 i.2.2) y) =
      GlobalTheory.Ker.ipO μ 𝓕 ((-(fockScale D i.1 : ℂ)⁻¹) • annih (heisO ψ S T) θ i.1 (cplxO (sS i.1) (sT i.1))
        (unitMap (BS i.1) (BT i.1) i.2.1 i.2.2) x) y
    rw [GlobalTheory.FockIndep.aPlus_eq, hann, GlobalTheory.Size.ipO_smul_right,
      GlobalTheory.Size.ipO_add_right hψ hHaar hFD hx (thd _ _ _ hy) (GlobalTheory.OrientedHeis.theta_smul _ (thd _ _ _ hy)),
      GlobalTheory.Size.ipO_smul_right, GlobalTheory.Size.ipO_smul_left,
      GlobalTheory.Size.ipO_add_left hψ hHaar hFD (thd _ _ _ hx) (GlobalTheory.OrientedHeis.theta_smul _ (thd _ _ _ hx)) hy,
      GlobalTheory.Size.ipO_smul_left, sk _ _ _ _ hx hy, sk _ _ _ _ hx hy, map_inv₀, Complex.conj_ofReal, map_neg,
      Complex.conj_I]
    ring
  have hzero : ∀ x : WO S T → ℂ, GlobalTheory.Ker.ipO μ 𝓕 x 0 = 0 := fun x => by
    simp [GlobalTheory.Ker.ipO]
  have key : ∀ β R, GlobalTheory.Ker.ipO μ 𝓕 (pureTensorO ψ θ S T sS sT BS BT f R)
      (pureTensorO ψ θ S T sS sT BS BT f (MvPolynomial.monomial β 1)) =
        R.coeff β * ((GlobalTheory.IndefiniteRowSideFullHecke.VacuumFockVectors.multiFact β : ℂ) * GlobalTheory.Ker.ipO μ 𝓕 f f) :=
    hip (GlobalTheory.Ker.ipO μ 𝓕) (fun x y z => GlobalTheory.Size.ipO_add_left hψ hHaar hFD x.2 y.2 z.2)
      (fun c x z => GlobalTheory.Size.ipO_smul_left μ 𝓕 c x z) hzero hadj1 hadj2
  have mem : ∀ R, IsThetaFunO ψ S T (pureTensorO ψ θ S T sS sT BS BT f R) := hmem
  change GlobalTheory.Ker.ipO μ 𝓕 _ _ = _
  rw [← GlobalTheory.Size.ipO_self]
  refine MvPolynomial.induction_on' Q (fun u c => ?_) (fun p q hp hq => ?_)
  · rw [show MvPolynomial.monomial u c = c • MvPolynomial.monomial u (1 : ℂ) by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul, GlobalTheory.Size.ipO_smul_right, key]
    have hF : fockIp P (c • MvPolynomial.monomial u (1 : ℂ)) =
        P.coeff u * starRingEnd ℂ c * (GlobalTheory.IndefiniteRowSideFullHecke.VacuumFockVectors.multiFact u : ℂ) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      unfold fockIp
      rw [Finset.sum_eq_single u]
      · simp [MvPolynomial.coeff_monomial, GlobalTheory.IndefiniteRowSideFullHecke.VacuumFockVectors.multiFact]
      · intro k _ hk
        simp [MvPolynomial.coeff_monomial, Ne.symm hk]
      · intro hu
        rw [MvPolynomial.mem_support_iff, not_not] at hu
        simp [hu]
    rw [hF]
    ring
  · rw [map_add, GlobalTheory.Size.ipO_add_right hψ hHaar hFD (mem P) (mem p) (mem q), hp, hq]
    simp only [fockIp, MvPolynomial.coeff_add, map_add, mul_add, add_mul, Finset.sum_add_distrib]
end GlobalTheory.FockIsometry
