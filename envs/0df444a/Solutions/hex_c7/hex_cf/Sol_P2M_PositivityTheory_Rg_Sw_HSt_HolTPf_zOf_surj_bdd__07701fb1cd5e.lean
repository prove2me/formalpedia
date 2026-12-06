-- Prove2me | solution 1 for P2M_PositivityTheory_Rg_Sw_HSt_HolTPf_zOf_surj_bdd__07701fb1cd5e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T02:26:12.949796+00:00
-- url     : https://prove2.me/submissions/e50d1389-e805-46fc-8865-dc6ec2c66a4d

import Definitions.hex_38.hex_5e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_HolTBase
import Definitions.hex_fb.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_ZOfSurjBdd
import Theorems.hex_76.hex_46.Thm_PositivityTheory_Rg_Sw_HSt_HolTPf_zOf_nm
import Theorems.hex_67.hex_5c.Thm_PositivityTheory_Rg_Sw_HSt_HolTPf_posdef_factor
import Theorems.hex_4b.hex_9a.Thm_PositivityTheory_Rg_Sw_HSt_HolTPf_norm_form_le
import Theorems.hex_22.hex_87.Thm_PositivityTheory_Rg_Sw_HSt_HolTPf_posdef_margin
import Theorems.hex_b6.hex_77.Thm_PositivityTheory_Rg_Sw_HSt_HolTPf_ImM_add
import Theorems.hex_a3.hex_7d.Thm_PositivityTheory_Rg_Sw_HSt_HolTPf_norm_ImM_le
import Theorems.hex_e3.hex_fe.Thm_PositivityTheory_Rg_Sw_HSt_HolTPf_dom_iff
import Theorems.hex_6d.hex_f4.Thm_PositivityTheory_Rg_Sw_HSt_HolTPf_mem_dom_of
import Theorems.hex_46.hex_b5.Thm_PositivityTheory_Rg_Sw_HSt_HolTPf_eig_bounds
import Theorems.hex_49.hex_a2.Thm_PositivityTheory_Rg_Sw_HSt_HolTPf_ReM_herm
import Theorems.hex_a1.hex_e4.Thm_PositivityTheory_Rg_Sw_HSt_HolTPf_norm_ReM_le
import Theorems.hex_e4.hex_99.Thm_PositivityTheory_Rg_Sw_HSt_HolTPf_ReM_ImM
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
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
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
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
import Theorems.hex_fb.hex_d8.Thm_PositivityTheory_Rg_Sw_AbsSt_IwaPf_key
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
open Matrix
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.HolTPf
open PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.LVs.HolB
variable {n : ℕ}
namespace PositivityTheory.Rg.Sw.HSt.HolTPf
theorem _root_.solution (W₀ : Fin n → Fin n → ℂ) (hW₀ : W₀ ∈ Dom n) : ∃ r > 0, Metric.closedBall W₀ r ⊆ Dom n ∧
    ∃ S : Set (GR n), IsCompact S ∧ ∀ W ∈ Metric.closedBall W₀ r, ∃ y ∈ S, zOf y = W := by
  obtain ⟨m, hm, hmarg⟩ := posdef_margin ((dom_iff W₀).mp hW₀)
  set r : ℝ := m / (2 * ((n : ℝ) ^ 2 + 1)) with hr_def
  have hr : 0 < r := by positivity
  have hnr : (n : ℝ) ^ 2 * r ≤ m / 2 := by
    rw [hr_def, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (n : ℝ)]
  have key : ∀ W ∈ Metric.closedBall W₀ r, ∀ v : Fin n → ℂ, m / 2 * ‖v‖ ^ 2 ≤ (star v ⬝ᵥ (ImM W *ᵥ v)).re := by
    intro W hW v
    have hWd : ‖W - W₀‖ ≤ r := by rwa [Metric.mem_closedBall, dist_eq_norm] at hW
    have hsplit : ImM W = ImM W₀ + ImM (W - W₀) := by rw [← ImM_add]; congr 1; abel
    have h1 := hmarg v
    have h2 : ‖star v ⬝ᵥ (ImM (W - W₀) *ᵥ v)‖ ≤ (n : ℝ) ^ 2 * r * ‖v‖ ^ 2 := by
      calc _ ≤ (n : ℝ) ^ 2 * ‖toP (ImM (W - W₀))‖ * ‖v‖ ^ 2 := norm_form_le (toP (ImM (W - W₀))) v
        _ ≤ (n : ℝ) ^ 2 * r * ‖v‖ ^ 2 := by
            gcongr
            exact (norm_ImM_le _).trans hWd
    have h4 := (abs_le.mp ((Complex.abs_re_le_norm _).trans h2)).1
    have h5 : (n : ℝ) ^ 2 * r * ‖v‖ ^ 2 ≤ m / 2 * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hnr (sq_nonneg _)
    rw [hsplit, add_mulVec, dotProduct_add, Complex.add_re]
    linarith
  have hball : Metric.closedBall W₀ r ⊆ Dom n := fun W hW => mem_dom_of W (m / 2) (by positivity) (key W hW)
  refine ⟨r, hr, hball, ?_⟩
  set R1 : ℝ := ‖W₀‖ + r with hR1
  set Δ : ℝ := Real.sqrt ((n : ℝ) ^ 2 * R1) with hΔ
  set δ : ℝ := Real.sqrt (m / 2 / n) with hδ
  have hR1n : 0 ≤ R1 := by positivity
  set P' : Set ((Fin n → Fin n → ℂ) × (Fin n → Fin n → ℂ) × (Fin n → Fin n → ℂ)) :=
    {p | (Matrix.of p.1)ᴴ = Matrix.of p.1} ∩ {p | Matrix.of p.2.2 * Matrix.of p.2.1 = 1} ∩
      {p | Matrix.of p.2.1 * Matrix.of p.2.2 = 1} ∩ {p | ‖p.1‖ ≤ R1} ∩ {p | ‖p.2.1‖ ≤ Δ} ∩ {p | ‖p.2.2‖ ≤ δ⁻¹}
    with hP'
  have hc1 : Continuous fun p : (Fin n → Fin n → ℂ) × (Fin n → Fin n → ℂ) × (Fin n → Fin n → ℂ) => Matrix.of p.1 :=
    continuous_fst
  have hc2 : Continuous fun p : (Fin n → Fin n → ℂ) × (Fin n → Fin n → ℂ) × (Fin n → Fin n → ℂ) => Matrix.of p.2.1 :=
    continuous_fst.comp continuous_snd
  have hc3 : Continuous fun p : (Fin n → Fin n → ℂ) × (Fin n → Fin n → ℂ) × (Fin n → Fin n → ℂ) => Matrix.of p.2.2 :=
    continuous_snd.comp continuous_snd
  have hclosed : IsClosed P' := by
    refine ((((( isClosed_eq hc1.matrix_conjTranspose hc1).inter (isClosed_eq (hc3.matrix_mul hc2) continuous_const)).inter
      (isClosed_eq (hc2.matrix_mul hc3) continuous_const)).inter (isClosed_le (continuous_norm.comp continuous_fst)
      continuous_const)).inter (isClosed_le (continuous_norm.comp (continuous_fst.comp continuous_snd))
      continuous_const)).inter (isClosed_le (continuous_norm.comp (continuous_snd.comp continuous_snd)) continuous_const)
  have hbdd : Bornology.IsBounded P' := by
    refine (Metric.isBounded_closedBall (x := 0) (r := R1 + Δ + δ⁻¹)).subset fun p hp => ?_
    obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, h1⟩, h2⟩, h3⟩ := hp
    simp only [Set.mem_setOf_eq] at h1 h2 h3
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Prod.norm_def]
    have hΔ0 : 0 ≤ Δ := Real.sqrt_nonneg _
    have hδ0 : 0 ≤ δ⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
    refine max_le ?_ (max_le ?_ ?_) <;> linarith
  have hcpt : IsCompact P' := Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  haveI : CompactSpace P' := isCompact_iff_compactSpace.mp hcpt
  let Ψ : P' → GR n := fun p => mkGR (nU (Matrix.of p.1.1) * mab (Matrix.of p.1.2.1) (Matrix.of p.1.2.2))
    (inG_nm p.2.1.1.1.1.1 p.2.1.1.1.1.2)
  have hval : Continuous fun p : P' => nU (Matrix.of p.1.1) * mab (Matrix.of p.1.2.1) (Matrix.of p.1.2.2) := by
    have g1 : Continuous fun p : P' => Matrix.of p.1.1 := hc1.comp continuous_subtype_val
    have g2 : Continuous fun p : P' => Matrix.of p.1.2.1 := hc2.comp continuous_subtype_val
    have g3 : Continuous fun p : P' => Matrix.of p.1.2.2 := hc3.comp continuous_subtype_val
    exact (continuous_const.matrix_fromBlocks g1 continuous_const continuous_const).matrix_mul
      (g2.matrix_fromBlocks continuous_const continuous_const g3.matrix_conjTranspose)
  have hΨ : Continuous Ψ := by
    refine continuous_induced_rng.2 (Units.continuous_iff.2 ⟨hval, ?_⟩)
    exact ((continuous_const.matrix_mul hval.matrix_conjTranspose).matrix_mul continuous_const)
  refine ⟨Set.range Ψ, isCompact_range hΨ, fun W hW => ?_⟩
  have hY : (ImM W).PosDef := (dom_iff W).mp (hball hW)
  obtain ⟨U, d, hU, hd, hdl, haa, hab, hba⟩ := posdef_factor hY
  have hWn : ‖W‖ ≤ R1 := by
    have : ‖W‖ ≤ ‖W₀‖ + ‖W - W₀‖ := by
      calc ‖W‖ = ‖W₀ + (W - W₀)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    have hWd : ‖W - W₀‖ ≤ r := by rwa [Metric.mem_closedBall, dist_eq_norm] at hW
    linarith
  have heig := fun j => eig_bounds hY (m / 2) R1 (by positivity) (key W hW) ((norm_ImM_le W).trans hWn) j
  have hdΔ : ∀ j, d j ≤ Δ := fun j => by
    rw [← Real.sqrt_sq (hd j).le, hdl j]
    exact Real.sqrt_le_sqrt (heig j).2
  have hdδ : ∀ j, (d j)⁻¹ ≤ δ⁻¹ := fun j => by
    have hn : (0 : ℝ) < n := by
      have : 0 < Fintype.card (Fin n) := Fintype.card_pos_iff.mpr ⟨j⟩
      simpa using this
    have hδpos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
    have : δ ≤ d j := by
      rw [← Real.sqrt_sq (hd j).le, hdl j]
      exact Real.sqrt_le_sqrt (heig j).1
    exact (inv_le_inv₀ (hd j) hδpos).mpr this
  set a : Matrix (Fin n) (Fin n) ℂ := U * diagonal (fun j => (d j : ℂ)) with ha
  set b : Matrix (Fin n) (Fin n) ℂ := diagonal (fun j => ((d j)⁻¹ : ℂ)) * star U with hb
  have hUe : ∀ i j, ‖U i j‖ ≤ 1 := fun i j => entry_norm_bound_of_unitary hU i j
  have hp : (toP (ReM W), toP a, toP b) ∈ P' := by
    refine ⟨⟨⟨⟨⟨ReM_herm W, hba⟩, hab⟩, (norm_ReM_le W).trans hWn⟩, ?_⟩, ?_⟩
    · show ‖toP a‖ ≤ Δ
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i =>
        (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => ?_
      show ‖a i j‖ ≤ Δ
      rw [ha, mul_diagonal, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hd j)]
      calc ‖U i j‖ * d j ≤ 1 * d j := mul_le_mul_of_nonneg_right (hUe i j) (hd j).le
        _ ≤ Δ := by rw [one_mul]; exact hdΔ j
    · show ‖toP b‖ ≤ δ⁻¹
      refine (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))).2 fun i =>
        (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))).2 fun j => ?_
      show ‖b i j‖ ≤ δ⁻¹
      rw [hb, diagonal_mul, norm_mul, star_apply, norm_star]
      rw [show ‖((d i)⁻¹ : ℂ)‖ = (d i)⁻¹ by
        rw [← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hd i))]]
      calc (d i)⁻¹ * ‖U j i‖ ≤ (d i)⁻¹ * 1 := mul_le_mul_of_nonneg_left (hUe j i) (inv_nonneg.mpr (hd i).le)
        _ ≤ δ⁻¹ := by rw [mul_one]; exact hdδ i
  refine ⟨Ψ ⟨_, hp⟩, Set.mem_range_self _, ?_⟩
  show zOf (mkGR (nU (ReM W) * mab a b) (inG_nm (ReM_herm W) hba)) = W
  rw [zOf_nm (ReM_herm W) hab hba, haa, ReM_ImM]
  rfl
end PositivityTheory.Rg.Sw.HSt.HolTPf
