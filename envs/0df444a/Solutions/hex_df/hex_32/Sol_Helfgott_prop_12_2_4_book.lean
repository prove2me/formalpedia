-- Prove2me | solution 1 for Helfgott.prop_12_2_4_book
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-08T11:13:20.77677+00:00
-- url     : https://prove2.me/submissions/9e984706-fd18-4dd4-a83c-472a49985173
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_09.hex_d3.Def_Helfgott_LargeSieveWeights
import Definitions.hex_21.hex_eb.Def_Helfgott_BookConstants
import Theorems.hex_47.hex_f1.Thm_Helfgott_weaken_136_book
import Theorems.hex_b8.hex_ad.Thm_Helfgott_regionL_book
import Theorems.hex_e0.hex_3a.Thm_Helfgott_regionS_book
import Theorems.hex_06.hex_0f.Thm_Helfgott_checkC2_suffices_book
import Theorems.hex_b0.hex_72.Thm_Helfgott_Phi2_small_book
import Theorems.hex_cc.hex_dd.Thm_Helfgott_Phi2_reduce_book
import Theorems.hex_64.hex_76.Thm_Helfgott_Phi2_base_book
import Theorems.hex_e3.hex_5a.Thm_Helfgott_Phi2_anti_book
import Theorems.hex_d1.hex_65.Thm_Helfgott_Gq_nonneg_q_book
import Theorems.hex_5d.hex_ca.Thm_Helfgott_hcc_large_book
import Theorems.hex_53.hex_36.Thm_Helfgott_large_q_hS_book
import Theorems.hex_9f.hex_a9.Thm_Helfgott_log_Q1_ge_book
open MeasureTheory Set Finset
open scoped BigOperators ArithmeticFunction.Moebius

set_option autoImplicit false
noncomputable section

theorem solution {Q Q₀ : ℝ} (hQ : 20000 * Q₀ ≤ Q) (hQ₀ : 1e5 ≤ Q₀)
    (hρ : Real.log Q₀ ≤ 0.6 * Real.log Q) {q : ℕ} (hq : 1 ≤ q) (hqQ : (q : ℝ) ≤ Q₀) {s : ℝ}
    (hs : 1 ≤ s) (hsQ : s ≤ Q₀ / q) :
    Helfgott.Gq q (Q₀ / (s * q)) ≤ (Real.log Q₀ + 2) / (Real.log Q + Helfgott.cE) * Helfgott.Gq q (Q / (s * q)) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hsq : 0 < s * q := by positivity
  have hR : 1 ≤ Q₀ / (s * q) := by
    rw [le_div_iff₀ hsq, one_mul]
    rw [le_div_iff₀ hq0] at hsQ
    exact hsQ
  have hLQ : 0 < Real.log Q + Helfgott.cE := by
    have : 0 < Real.log Q := Real.log_pos (by linarith)
    unfold Helfgott.cE
    norm_num at *
    linarith
  have hG' := Helfgott.Gq_nonneg_q_book q (Q / (s * q))
  set R := Q₀ / (s * q) with hRdef
  rcases le_or_gt 22000000000 q with hbig | hsmall
  · refine Helfgott.weaken_136_book hG' hLQ ?_
    rcases le_or_gt (Helfgott.lamQ q) R with hL | hL
    · exact Helfgott.regionL_book hQ hQ₀ hρ hq hs hR hL
    have hq' : (22000000000 : ℝ) ≤ q := by exact_mod_cast hbig
    have hlq : 3 ≤ Real.log q := by
      have := Helfgott.log_Q1_ge_book.trans (Real.log_le_log (by norm_num) hq')
      linarith
    exact Helfgott.regionS_book hQ hQ₀ hρ hq hs hR (by norm_num) hlq
      (Helfgott.hcc_large_book hbig) (Helfgott.large_q_hS_book hbig hR hL)
  · refine Helfgott.checkC2_suffices_book hQ hQ₀ hρ hq hs hR ?_
    set n := ⌊R⌋₊
    have hn1 : 1 ≤ n := Nat.le_floor (by exact_mod_cast hR)
    rcases le_or_gt n 3 with hn3 | hn4
    · exact Helfgott.Phi2_small_book hq hsmall hn1 hn3
    · have h := Helfgott.Phi2_reduce_book hn1 (fun A hA => Helfgott.Phi2_base_book hA (by omega)) q hq hsmall
      exact (Helfgott.Phi2_anti_book q n (le_max_left _ _)).trans h
