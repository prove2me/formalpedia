-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.double_count
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:05:31.373659+00:00
-- url     : https://prove2.me/submissions/39ce0cc5-a6a1-4de0-b2a6-834714ee5ee1

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_9d.hex_1b.Thm_Formalism_GM_FrozenVariableComponents_comb_castSucc
import Theorems.hex_6e.hex_62.Thm_Formalism_GM_FrozenVariableComponents_comb_last
import Theorems.hex_10.hex_3f.Thm_Formalism_GM_FrozenVariableComponents_etaPart_apply
import Theorems.hex_68.hex_34.Thm_Formalism_GM_FrozenVariableComponents_etaPart_comb
import Theorems.hex_9d.hex_6b.Thm_Formalism_GM_FrozenVariableComponents_llPart_apply
import Theorems.hex_dc.hex_c6.Thm_Formalism_GM_FrozenVariableComponents_llPart_comb
import Theorems.hex_3b.hex_cb.Thm_Formalism_GM_M_FB_evVal_castSucc
import Theorems.hex_b5.hex_f9.Thm_Formalism_GM_M_FB_evVal_last
import Theorems.hex_7a.hex_72.Thm_Formalism_GM_M_FB_ext_castSucc
import Theorems.hex_27.hex_4e.Thm_Formalism_GM_M_FB_ext_last
import Theorems.hex_12.hex_5c.Thm_Formalism_GM_M_FB_res_apply
import Theorems.hex_f0.hex_3f.Thm_Formalism_GM_M_FB_res_ext
import Theorems.hex_21.hex_b4.Thm_Formalism_GM_M_FB_snoc_deg_castSucc
import Theorems.hex_65.hex_e6.Thm_Formalism_GM_M_FB_snoc_deg_last
import Theorems.hex_47.hex_68.Thm_Formalism_GM_M_FB_snoc_vec_castSucc
import Theorems.hex_0d.hex_48.Thm_Formalism_GM_M_FB_snoc_vec_last
import Theorems.hex_b0.hex_cb.Thm_Formalism_GM_ProgressionMeanBounds_swap
import Theorems.hex_25.hex_07.Thm_Formalism_GM_QuotientRingDecomposition_E_apply
import Theorems.hex_af.hex_d3.Thm_Formalism_GM_QuotientRingDecomposition_divQ_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c0.hex_47.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_apply
import Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_G_GLWeightTheory_prodRepresentation_apply
import Theorems.hex_43.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_restrictRepresentation_coe
import Theorems.hex_42.hex_88.Thm_Formalism_MainNotions_G_GLWeightTheory_restricted_operator_coe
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
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_castSucc
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_last
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_comb
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_comb
attribute [local simp] Formalism.GM.M.FB.evVal_castSucc
attribute [local simp] Formalism.GM.M.FB.evVal_last
attribute [local simp] Formalism.GM.M.FB.ext_castSucc
attribute [local simp] Formalism.GM.M.FB.ext_last
attribute [local simp] Formalism.GM.M.FB.res_apply
attribute [local simp] Formalism.GM.M.FB.res_ext
attribute [local simp] Formalism.GM.M.FB.snoc_deg_castSucc
attribute [local simp] Formalism.GM.M.FB.snoc_deg_last
attribute [local simp] Formalism.GM.M.FB.snoc_vec_castSucc
attribute [local simp] Formalism.GM.M.FB.snoc_vec_last
attribute [local simp] Formalism.GM.QuotientRingDecomposition.E_apply
attribute [local simp] Formalism.GM.QuotientRingDecomposition.divQ_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.homRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.prodRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restrictRepresentation_coe
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restricted_operator_coe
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
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Finset
open Classical
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution {α δ : Type*} (A : Finset α) (Dl : Finset δ) (rel : δ → α → Prop)
    (n rk m : δ → α → ℝ) (ε K : ℝ) (hε : 0 ≤ ε) (hK : 0 ≤ K)
    (hn : ∀ d ∈ Dl, ∀ a ∈ A, 0 ≤ n d a) (hm : ∀ d ∈ Dl, ∀ a ∈ A, 0 ≤ m d a)
    (hrk : ∀ d ∈ Dl, ∀ a ∈ A, rel d a → m d a / 2 ≤ rk d a)
    (hC5 : ∀ d ∈ Dl, ∑ a ∈ A.filter (rel d), n d a ≤ ε * ∑ a ∈ A.filter (rel d), m d a)
    (hFlat : ∀ a ∈ A, ∀ a' ∈ A, ∑ d ∈ Dl.filter (fun d => rel d a), m d a ≤
      K * ∑ d ∈ Dl.filter (fun d => rel d a'), m d a') :
    ∑ a ∈ A, (∑ d ∈ Dl.filter (fun d => rel d a), n d a) / (∑ d ∈ Dl.filter (fun d => rel d a), rk d a) ≤
      2 * ε * K * A.card := by
  set N : α → ℝ := fun a => ∑ d ∈ Dl.filter (fun d => rel d a), n d a with hN
  set M : α → ℝ := fun a => ∑ d ∈ Dl.filter (fun d => rel d a), m d a with hM
  set Den : α → ℝ := fun a => ∑ d ∈ Dl.filter (fun d => rel d a), rk d a with hDen
  have hN0 : ∀ a ∈ A, 0 ≤ N a := fun a ha => Finset.sum_nonneg fun d hd => hn d (Finset.mem_filter.1 hd).1 a ha
  have hM0 : ∀ a ∈ A, 0 ≤ M a := fun a ha => Finset.sum_nonneg fun d hd => hm d (Finset.mem_filter.1 hd).1 a ha
  have hDM : ∀ a ∈ A, M a / 2 ≤ Den a := by
    intro a ha
    simp only [hM, hDen]
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun d hd => hrk d (Finset.mem_filter.1 hd).1 a ha (Finset.mem_filter.1 hd).2
  have swap : ∀ f : δ → α → ℝ, ∑ a ∈ A, ∑ d ∈ Dl.filter (fun d => rel d a), f d a =
      ∑ d ∈ Dl, ∑ a ∈ A.filter (rel d), f d a := by
    intro f
    simp only [Finset.sum_filter]
    exact Finset.sum_comm
  have hNM : ∑ a ∈ A, N a ≤ ε * ∑ a ∈ A, M a := by
    simp only [hN, hM]
    rw [swap n, swap m, Finset.mul_sum]
    exact Finset.sum_le_sum hC5
  set T : ℝ := ∑ a ∈ A, M a with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg hM0
  have hc0 : 0 ≤ K * (A.card : ℝ) := mul_nonneg hK (Nat.cast_nonneg _)
  rcases hT0.eq_or_lt with h0 | hpos
  · have hNs : ∑ a ∈ A, N a ≤ 0 := by rw [← h0, mul_zero] at hNM; exact hNM
    have hNz : ∀ a ∈ A, N a = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hN0).1 (le_antisymm hNs (Finset.sum_nonneg hN0))
    have hz : ∑ a ∈ A, N a / Den a = 0 := Finset.sum_eq_zero fun a ha => by rw [hNz a ha, zero_div]
    rw [hz]
    have := mul_nonneg hε hc0
    nlinarith
  · have hTa : ∀ a ∈ A, T ≤ K * (A.card : ℝ) * M a := by
      intro a ha
      calc T = ∑ a' ∈ A, M a' := rfl
        _ ≤ ∑ _a' ∈ A, K * M a := Finset.sum_le_sum fun a' ha' => hFlat a' ha' a ha
        _ = K * (A.card : ℝ) * M a := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hterm : ∀ a ∈ A, N a / Den a ≤ N a * (2 * (K * (A.card : ℝ)) / T) := by
      intro a ha
      have h1 := hTa a ha
      have hMa := hM0 a ha
      have hcpos : 0 < K * (A.card : ℝ) := by
        rcases hc0.eq_or_lt with h | h
        · rw [← h, zero_mul] at h1; linarith
        · exact h
      have hD := hDM a ha
      have hDpos : 0 < Den a := by
        have : 0 < M a := by
          by_contra hc
          have : M a = 0 := le_antisymm (not_lt.1 hc) hMa
          rw [this, mul_zero] at h1; linarith
        linarith
      rw [div_le_iff₀ hDpos]
      have h2 : 1 ≤ 2 * (K * (A.card : ℝ)) / T * Den a := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hpos, one_mul]
        nlinarith
      calc N a = N a * 1 := (mul_one _).symm
        _ ≤ N a * (2 * (K * (A.card : ℝ)) / T * Den a) := mul_le_mul_of_nonneg_left h2 (hN0 a ha)
        _ = N a * (2 * (K * (A.card : ℝ)) / T) * Den a := by ring
    calc ∑ a ∈ A, N a / Den a ≤ ∑ a ∈ A, N a * (2 * (K * (A.card : ℝ)) / T) := Finset.sum_le_sum hterm
      _ = (∑ a ∈ A, N a) * (2 * (K * (A.card : ℝ)) / T) := by rw [Finset.sum_mul]
      _ ≤ (ε * T) * (2 * (K * (A.card : ℝ)) / T) :=
          mul_le_mul_of_nonneg_right hNM (div_nonneg (by linarith) hT0)
      _ = 2 * ε * K * A.card := by field_simp
end Formalism.MainNotions.G.CountingStatementReduction
