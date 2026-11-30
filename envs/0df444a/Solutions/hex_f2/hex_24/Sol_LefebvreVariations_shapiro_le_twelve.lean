-- Prove2me | solution 1 for LefebvreVariations.shapiro_le_twelve
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T18:01:44.86083+00:00
-- url     : https://prove2.me/submissions/4c1f616c-cb9f-4003-af53-12e9bff7ef0a

import Mathlib


lemma shapiro_aux (n N b : ℕ) (hN0 : 0 < N) (hN : N < 2 ^ b)
    (hlo : ((n : ℝ) ^ 2 / 2) ^ 2 < 36 * (n : ℝ) ^ 3)
    (hhi : (1 + 0.7 * (b : ℝ) - (n : ℝ) ^ 2 / 2) ^ 2 < 36 * (n : ℝ) ^ 3) :
    ((harmonic N : ℝ) - (n : ℝ) ^ 2 / 2) ^ 2 < 36 * (n : ℝ) ^ 3 := by
  have h0 : (0 : ℝ) ≤ (harmonic N : ℝ) := by exact_mod_cast (harmonic_pos hN0.ne').le
  have hlog : Real.log N ≤ b * Real.log 2 := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by exact_mod_cast hN0)
    exact_mod_cast hN.le
  have hl2 := Real.log_two_lt_d9
  have hU : (harmonic N : ℝ) ≤ 1 + 0.7 * (b : ℝ) := by
    have := harmonic_le_one_add_log N
    have hb : (0 : ℝ) ≤ b := by positivity
    nlinarith
  have hn : (0 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by positivity
  rcases le_total ((harmonic N : ℝ)) ((n : ℝ) ^ 2 / 2) with h | h
  · nlinarith
  · nlinarith

theorem solution :
    let δ (n : ℕ) : ℕ := ∏ j ∈ Finset.Ico 1 n, (Finset.Icc 1 j).lcm id
    ∀ n : ℕ, 1 ≤ n → n ≤ 12 → ((harmonic (δ n) : ℝ) - (n : ℝ)^2/2)^2 < 36*(n : ℝ)^3 := by
  intro δ n h1 h12
  interval_cases n
  · exact shapiro_aux 1 (δ 1) 1 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  · exact shapiro_aux 2 (δ 2) 1 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  · exact shapiro_aux 3 (δ 3) 2 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  · exact shapiro_aux 4 (δ 4) 4 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  · exact shapiro_aux 5 (δ 5) 8 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  · exact shapiro_aux 6 (δ 6) 14 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  · exact shapiro_aux 7 (δ 7) 19 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  · exact shapiro_aux 8 (δ 8) 28 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  · exact shapiro_aux 9 (δ 9) 38 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  · exact shapiro_aux 10 (δ 10) 49 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  · exact shapiro_aux 11 (δ 11) 61 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  · exact shapiro_aux 12 (δ 12) 75 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
