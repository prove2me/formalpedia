-- Prove2me | solution 1 for Formalism.MainNotions.Pk.admissible_tops_mertens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:44:00.211337+00:00
-- url     : https://prove2.me/submissions/ae9d420a-5e01-4235-a52f-feadd11ab39c

import Definitions.hex_47.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCountTheoremWithConstants
import Definitions.hex_be.hex_4b.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSa
import Definitions.hex_91.hex_32.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSb
import Definitions.hex_35.hex_d3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CMFieldLemmas
import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Definitions.hex_08.hex_76.Def_Formalism_SharpRestriction_GrowthBounds_JointsLit
import Definitions.hex_f8.hex_cf.Def_Formalism_SharpRestriction_SmoothDesignExistence_AdmissibleTopsMertens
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
import Theorems.hex_25.hex_07.Thm_Formalism_GM_QuotientRingDecomposition_E_apply
import Theorems.hex_af.hex_d3.Thm_Formalism_GM_QuotientRingDecomposition_divQ_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c0.hex_47.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_apply
import Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_G_GLWeightTheory_prodRepresentation_apply
import Theorems.hex_43.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_restrictRepresentation_coe
import Theorems.hex_42.hex_88.Thm_Formalism_MainNotions_G_GLWeightTheory_restricted_operator_coe
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_6d.hex_73.Thm_Formalism_MainNotions_PlaneGram_divE_apply
import Theorems.hex_e5.hex_0a.Thm_Formalism_MainNotions_PlaneGram_letE_apply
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.homRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.prodRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restrictRepresentation_coe
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restricted_operator_coe
attribute [local simp] Formalism.MainNotions.PlaneGram.divE_apply
attribute [local simp] Formalism.MainNotions.PlaneGram.letE_apply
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


section
noncomputable section
namespace Formalism.MainNotions.Pk
open Formalism.BasicNotions
private lemma sum_log_div_le_two_mul_mul_add_two (s : Finset ℕ) (T : ℝ) (hT : 0 ≤ T)
    (hs : ∀ p ∈ s, 1 ≤ p ∧ p < ⌈Real.exp T⌉₊) :
    ∑ p ∈ s, Real.log p / p ≤ 2 * T * (T + 2) := by
  have hterm : ∀ p ∈ s, Real.log p / p ≤ T * (2 / ((p : ℝ) + 1)) := by
    intro p hp
    obtain ⟨h1, h2⟩ := hs p hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast h1
    have hp0 : (0 : ℝ) < p := by linarith
    have hpe : (p : ℝ) < Real.exp T := Nat.lt_ceil.1 h2
    have hlog : Real.log p ≤ T := by
      have h := Real.log_le_log hp0 hpe.le
      rwa [Real.log_exp] at h
    have e1 : Real.log p / p ≤ T / p := by gcongr
    have h3 : 1 / (p : ℝ) ≤ 2 / ((p : ℝ) + 1) := by
      first
      | (rw [div_le_div_iff₀ hp0 (by linarith)]; linarith)
      | (rw [div_le_div_iff hp0 (by linarith)]; linarith)
    have e2 : T / p ≤ T * (2 / ((p : ℝ) + 1)) := by
      calc T / p = T * (1 / p) := by ring
        _ ≤ T * (2 / ((p : ℝ) + 1)) := mul_le_mul_of_nonneg_left h3 hT
    linarith
  have hsub : s ⊆ Finset.range ⌈Real.exp T⌉₊ := fun p hp => Finset.mem_range.2 (hs p hp).2
  have hh : ∑ p ∈ Finset.range ⌈Real.exp T⌉₊, ((p : ℝ) + 1)⁻¹ = (harmonic ⌈Real.exp T⌉₊ : ℝ) := by
    first
    | simp [harmonic]
    | (rw [harmonic]; push_cast; rfl)
  have hlN : Real.log (⌈Real.exp T⌉₊ : ℝ) ≤ T + 1 := by
    rcases Nat.eq_zero_or_pos ⌈Real.exp T⌉₊ with h0 | h0
    · rw [h0]
      simp only [Nat.cast_zero, Real.log_zero]
      linarith
    · have hN0 : (0 : ℝ) < (⌈Real.exp T⌉₊ : ℝ) := by exact_mod_cast h0
      have hE : (1 : ℝ) ≤ Real.exp T := Real.one_le_exp hT
      have hc := Nat.ceil_lt_add_one (Real.exp_pos T).le
      have hNle : (⌈Real.exp T⌉₊ : ℝ) ≤ 2 * Real.exp T := by linarith
      have h2 := Real.log_le_log hN0 hNle
      rw [Real.log_mul (by norm_num) (Real.exp_pos T).ne', Real.log_exp] at h2
      have hl2 : Real.log 2 ≤ 1 := by
        have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
        linarith
      linarith
  calc ∑ p ∈ s, Real.log p / p ≤ ∑ p ∈ s, T * (2 / ((p : ℝ) + 1)) := Finset.sum_le_sum hterm
    _ ≤ ∑ p ∈ Finset.range ⌈Real.exp T⌉₊, T * (2 / ((p : ℝ) + 1)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)
    _ = 2 * T * ∑ p ∈ Finset.range ⌈Real.exp T⌉₊, ((p : ℝ) + 1)⁻¹ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun p _ => by ring)
    _ ≤ 2 * T * (1 + Real.log (⌈Real.exp T⌉₊ : ℝ)) := by
        rw [hh]
        exact mul_le_mul_of_nonneg_left (harmonic_le_one_add_log _) (by positivity)
    _ ≤ 2 * T * (T + 2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
end Formalism.MainNotions.Pk
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pk
open Formalism.BasicNotions
namespace Formalism.MainNotions.Pk
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (h : TopsF Fm) : G.Adm2F Fm := by
  obtain ⟨⟨xa, hTT⟩, Cb, hCb, xb, hBad⟩ := h
  unfold G.Adm2F G.Ev
  refine ⟨max (max xa xb) (max (Fm.x1 + 1) ((16 * Cb + 2) ^ (3 / eps))), fun x hx i => ?_⟩
  have hxa : xa ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxb : xb ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx1' : Fm.x1 + 1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx1 : Fm.x1 < x := by linarith
  have hxc : (16 * Cb + 2) ^ (3 / eps) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  obtain ⟨hT1, hT2⟩ := hTT x hxa i
  have hB := hBad x hxb i
  unfold ChBad_at at hB
  have hLx : (Fm.L x i).sc.x = x := Fm.L_x x i hx1
  have hLe : (Fm.L x i).sc.eps = eps := Fm.L_eps x i
  have he' : 0 < (Fm.L x i).sc.eps := (Fm.L x i).sc.eps_pos
  have he : 0 < eps := by rw [← hLe]; exact he'
  have hy1 : 1 < (Fm.L x i).sc.x := (Fm.L x i).sc.one_lt_alt
  have hy0 : 0 < (Fm.L x i).sc.x := by linarith
  have hT0 : 0 ≤ (Fm.L x i).sc.x ^ ((Fm.L x i).sc.eps / 3) := by positivity
  have hTbig : 16 * Cb + 2 ≤ (Fm.L x i).sc.x ^ ((Fm.L x i).sc.eps / 3) := by
    rw [hLx, hLe]
    have hc : (0 : ℝ) ≤ 16 * Cb + 2 := by linarith
    have hne : eps ≠ 0 := he.ne'
    have hm : 3 / eps * (eps / 3) = 1 := by
      first
      | (field_simp; ring)
      | field_simp
    calc 16 * Cb + 2 = ((16 * Cb + 2) ^ (3 / eps)) ^ (eps / 3) := by
          rw [← Real.rpow_mul hc, hm, Real.rpow_one]
      _ ≤ x ^ (eps / 3) := Real.rpow_le_rpow (by positivity) hxc (by positivity)
  have hS := sum_log_div_le_two_mul_mul_add_two (largeOrderResiduePrimes (Fm.L x i)) ((Fm.L x i).sc.x ^ ((Fm.L x i).sc.eps / 3)) hT0
    (fun p hp => by
      simp only [largeOrderResiduePrimes, Finset.mem_filter, Finset.mem_range] at hp
      exact ⟨hp.2.1.one_lt.le, hp.1⟩)
  have hBTT : AuxBlock8.BTT (Fm.D x i) (Fm.L x i) (Fm.Gx x i) ≤
      ∑ p ∈ largeOrderResiduePrimes (Fm.L x i), Real.log p / p * ((badTops (Fm.Gx x i) p).card : ℝ) := by
    unfold AuxBlock8.BTT
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      simp only [AuxBlock8.primesResidueBelow, largeOrderResiduePrimes, Finset.mem_filter, Finset.mem_range] at hp ⊢
      exact ⟨hp.1.1, hp.1.2.1, hp.1.2.2.2, hp.2⟩
    · intro p _ _
      have hl : 0 ≤ Real.log (p : ℝ) := by
        rcases Nat.eq_zero_or_pos p with h0 | h0
        · simp [h0]
        · exact Real.log_nonneg (by exact_mod_cast h0)
      exact mul_nonneg (div_nonneg hl (Nat.cast_nonneg p)) (Nat.cast_nonneg _)
  have hdn : 0 ≤ (Fm.L x i).sc.delta1 * (Fm.D x i).R.n := by
    have hc0 : (0 : ℝ) ≤ ((Fm.D x i).host.TT.card : ℝ) := Nat.cast_nonneg _
    linarith
  have hA : 0 < (Fm.L x i).sc.x ^ (-2 : ℝ) := by positivity
  have hpow : (Fm.L x i).sc.x ^ (-2 + (Fm.L x i).sc.eps) =
      (Fm.L x i).sc.x ^ (-2 : ℝ) * ((Fm.L x i).sc.x ^ ((Fm.L x i).sc.eps / 3)) ^ 3 := by
    have h3 : (Fm.L x i).sc.eps = (Fm.L x i).sc.eps / 3 * ((3 : ℕ) : ℝ) := by push_cast; ring
    rw [Real.rpow_add hy0, ← Real.rpow_natCast, ← Real.rpow_mul hy0.le, ← h3]
  unfold AuxBlock8.adm2
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  rw [hpow]
  obtain ⟨T, hTe⟩ : ∃ T, T = (Fm.L x i).sc.x ^ ((Fm.L x i).sc.eps / 3) := ⟨_, rfl⟩
  obtain ⟨A, hAe⟩ : ∃ A, A = (Fm.L x i).sc.x ^ (-2 : ℝ) := ⟨_, rfl⟩
  rw [← hTe] at hS hTbig hT0 ⊢
  rw [← hAe] at hA hB ⊢
  have k1 : 16 * Cb * (T + 2) ≤ T ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hTbig hT0]
  have k2 := mul_le_mul_of_nonneg_left k1
    (div_nonneg (mul_nonneg (mul_nonneg hdn hA.le) hT0) (by norm_num : (0 : ℝ) ≤ 2))
  have k3 := mul_le_mul_of_nonneg_left hS
    (mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * (Cb * A)) hdn)
  have k4 := mul_le_mul_of_nonneg_right hT1 (by positivity : (0 : ℝ) ≤ A * T ^ 3)
  linarith [hBTT, hB, k2, k3, k4]
end Formalism.MainNotions.Pk
