-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot33.PrimeReciprocalSums.sum_sq_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:31:57.523143+00:00
-- url     : https://prove2.me/submissions/2fb0a77f-25b0-4662-94f1-60d1239725b4

import Mathlib
import Definitions.hex_b8.hex_0e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SecondPropositionEveryLocalisation
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Theorems.hex_a5.hex_a2.Thm_Formalism_MainNotions_UnusedSlot33_PrimeReciprocalSums_sum_inv_sq_le
import Theorems.hex_62.hex_e1.Thm_Formalism_MainNotions_UnusedSlot33_PrimeReciprocalSums_sum_log_sq_le
import Theorems.hex_f8.hex_23.Thm_Formalism_MainNotions_UnusedSlot33_PrimeReciprocalSums_sum_split
import Theorems.hex_30.hex_0f.Thm_Formalism_MainNotions_UnusedSlot33_PrimeReciprocalSums_size_of_form
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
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


section
noncomputable section
namespace Formalism.MainNotions.UnusedSlot33
open Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.TwoAdicCyclotomicDecomposition
open Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices
namespace PrimeReciprocalSums
private theorem div_sq_le_div_sq_of_le_of_le (a A c L : ℝ) (hA : 0 ≤ A) (haA : a ≤ A) (hc : 0 < c)
    (hcL : c ≤ L) : a / L ^ 2 ≤ A / c ^ 2 := by
  have hL : 0 < L := lt_of_lt_of_le hc hcL
  calc a / L ^ 2 ≤ A / L ^ 2 := by gcongr
    _ ≤ A / c ^ 2 := by gcongr
end PrimeReciprocalSums
open PrimeReciprocalSums
end Formalism.MainNotions.UnusedSlot33
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot33
open Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.TwoAdicCyclotomicDecomposition
open Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices
open Formalism.MainNotions.UnusedSlot33.PrimeReciprocalSums
namespace Formalism.MainNotions.UnusedSlot33.PrimeReciprocalSums
theorem _root_.solution (m : ℕ) (hm : 4 ≤ m) (S : Finset ℕ)
    (hS : ∀ l ∈ S, 2 ≤ l ∧ (l % m = 1 ∨ (l + 1) % m = 0)) :
    ∑ l ∈ S, Real.log l / (l : ℝ) ^ 2 ≤
      2 * (16 / 9 / (m : ℝ) ^ 2 * ((Real.log 2 + Real.log m) * 2 + 2)) := by
  classical
  have hm0 : (0 : ℝ) < m := by
    have : (4 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hm4' : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hB : 0 ≤ Real.log 2 + Real.log m :=
    add_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by linarith))
  set N := S.sup id with hNdef
  have hS' : ∀ l ∈ S, 2 ≤ l ∧ l ≤ N ∧ (l % m = 1 ∨ (l + 1) % m = 0) := by
    intro l hl
    exact ⟨(hS l hl).1, Finset.le_sup (f := id) hl, (hS l hl).2⟩
  have hG0 : ∀ q : ℕ, 0 ≤ 16 / 9 / (m : ℝ) ^ 2 *
      ((Real.log 2 + Real.log m) / (q : ℝ) ^ 2 + Real.log q / (q : ℝ) ^ 2) := by
    intro q
    apply mul_nonneg (by positivity)
    exact add_nonneg (div_nonneg hB (sq_nonneg _)) (div_nonneg (Real.log_natCast_nonneg q) (sq_nonneg _))
  have hFG : ∀ l ∈ S, ∀ q : ℕ, 1 ≤ q → (l = m * q + 1 ∨ l + 1 = m * q) →
      Real.log l / (l : ℝ) ^ 2 ≤ 16 / 9 / (m : ℝ) ^ 2 *
        ((Real.log 2 + Real.log m) / (q : ℝ) ^ 2 + Real.log q / (q : ℝ) ^ 2) := by
    intro l hl q hq hlq
    have hsz := size_of_form m q l hm hq hlq
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
    have hmne : (m : ℝ) ≠ 0 := hm0.ne'
    have hqne : (q : ℝ) ≠ 0 := hq0.ne'
    have hc : (0 : ℝ) < (3 / 4 : ℝ) * ((m : ℝ) * q) := by positivity
    have hl1 : (1 : ℝ) ≤ l := by
      have : (2 : ℝ) ≤ l := by exact_mod_cast (hS l hl).1
      linarith
    have hlog : Real.log l ≤ Real.log 2 + Real.log m + Real.log q := by
      rw [← Real.log_mul (by norm_num) hm0.ne', ← Real.log_mul (mul_pos (by norm_num) hm0).ne' hq0.ne']
      exact Real.log_le_log (by linarith) (by linarith [hsz.2])
    have hA : 0 ≤ Real.log 2 + Real.log m + Real.log q := le_trans (Real.log_nonneg hl1) hlog
    have h1 := div_sq_le_div_sq_of_le_of_le _ _ _ _ hA hlog hc hsz.1
    have e : (Real.log 2 + Real.log m + Real.log q) / ((3 / 4 : ℝ) * ((m : ℝ) * q)) ^ 2
        = 16 / 9 / (m : ℝ) ^ 2 * ((Real.log 2 + Real.log m) / (q : ℝ) ^ 2 + Real.log q / (q : ℝ) ^ 2) := by
      field_simp <;> ring
    linarith
  have h := sum_split m hm S N hS' (fun l => Real.log l / (l : ℝ) ^ 2)
    (fun q => 16 / 9 / (m : ℝ) ^ 2 * ((Real.log 2 + Real.log m) / (q : ℝ) ^ 2 + Real.log q / (q : ℝ) ^ 2))
    hG0 hFG
  try simp only at h
  have hsum : ∑ q ∈ Finset.Icc 1 N, 16 / 9 / (m : ℝ) ^ 2 *
      ((Real.log 2 + Real.log m) / (q : ℝ) ^ 2 + Real.log q / (q : ℝ) ^ 2)
      = 16 / 9 / (m : ℝ) ^ 2 * (Real.log 2 + Real.log m) * ∑ q ∈ Finset.Icc 1 N, (1 : ℝ) / (q : ℝ) ^ 2
        + 16 / 9 / (m : ℝ) ^ 2 * ∑ q ∈ Finset.Icc 1 N, Real.log q / (q : ℝ) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q _
    ring
  have hc1 : (0 : ℝ) ≤ 16 / 9 / (m : ℝ) ^ 2 := by positivity
  have i1 := mul_le_mul_of_nonneg_left (sum_inv_sq_le N) (mul_nonneg hc1 hB)
  have i2 := mul_le_mul_of_nonneg_left (sum_log_sq_le N) hc1
  nlinarith
end Formalism.MainNotions.UnusedSlot33.PrimeReciprocalSums
