-- Prove2me | solution 1 for CompanionTheory.D.gk.RF.near_cusp_estimate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:57:03.232886+00:00
-- url     : https://prove2.me/submissions/b71144ab-6fc3-4119-9053-0ba44f7a3b56

import Definitions.hex_ba.hex_b0.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_IntegrableMulBc
import Definitions.hex_0b.hex_74.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_ShortIsot
import Definitions.hex_07.hex_1b.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_FiniteDimensionalFromLinearForms
import Theorems.hex_c6.hex_32.Thm_CompanionTheory_D_gk_RF_compact_integral_quotient_bound
import Theorems.hex_1e.hex_29.Thm_CompanionTheory_D_gk_RF_uniform_continuity_estimate
import Theorems.hex_72.hex_ff.Thm_CompanionTheory_D_gk_RF_diff_est
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open MeasureTheory Topology Filter Set
open scoped ENNReal Pointwise
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.RF
namespace CompanionTheory.D.gk.RF
theorem _root_.solution : NearEst := by
  intro G _ _ _ _ _ _ _ _ μ _ Γ _ D hD hd α hc hs C hC e he
  have hα : Integrable α μ := hc.integrable_of_hasCompactSupport hs
  obtain ⟨B, hB, hU⟩ := uniform_continuity_estimate G α hc hs
  obtain ⟨M, hM, hL⟩ := compact_integral_quotient_bound G μ Γ D hD hd _ (hC.mul hB)
  obtain ⟨d, hd0, hde⟩ : ∃ d : ℝ, 0 < d ∧ ENNReal.ofReal d ^ 2 * M ≤ e := by
    have ht : Tendsto (fun d : ℝ => ENNReal.ofReal d ^ 2 * M) (𝓝[>] 0) (𝓝 (ENNReal.ofReal 0 ^ 2 * M)) :=
      ENNReal.Tendsto.mul_const (((ENNReal.continuous_pow 2).comp ENNReal.continuous_ofReal).continuousWithinAt)
        (Or.inr hM)
    rw [ENNReal.ofReal_zero, zero_pow two_ne_zero, zero_mul] at ht
    exact ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and (ht.eventually (ge_mem_nhds he))).exists
  obtain ⟨U, hU1, hUe⟩ := hU d hd0
  obtain ⟨t, htC, ht⟩ := hC.elim_nhds_subcover (fun p => (fun x => p⁻¹ * x) ⁻¹' U) fun p _ =>
    (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds (by simpa using hU1)
  refine ⟨t.card, fun i => t.equivFin.symm i, fun h hh hΓ h0 x hx => ?_⟩
  obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (ht hx)
  have h1 := diff_est hα hh hB (hUe _ hxp) p
  have h2 := h0 (t.equivFin ⟨p, hp⟩)
  simp only [Equiv.symm_apply_apply] at h2
  rw [mul_inv_cancel_left, h2, sub_zero] at h1
  have h3 : ∫⁻ y in B, ‖h (p * y)‖ₑ ∂μ ≤ ∫⁻ y in C * B, ‖h y‖ₑ ∂μ := by
    rw [← (measurePreserving_mul_left μ p).setLIntegral_comp_preimage_emb (measurableEmbedding_mulLeft p)
      (fun y => ‖h y‖ₑ) (C * B)]
    exact lintegral_mono_set fun y hy => ⟨p, htC p hp, y, hy, rfl⟩
  have h4 := hL (fun y => ‖h y‖ₑ) hh.1.measurable.enorm fun g hg y => by simp only [hΓ g hg]
  calc _ ≤ (ENNReal.ofReal d * ∫⁻ y in C * B, ‖h y‖ₑ ∂μ) ^ 2 := by gcongr; exact h1.trans (by gcongr)
    _ ≤ ENNReal.ofReal d ^ 2 * (M * sq μ D h) := by rw [mul_pow]; gcongr; exact h4
    _ ≤ _ := by rw [← mul_assoc]; gcongr
end CompanionTheory.D.gk.RF
