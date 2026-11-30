-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.isolation_tradeoff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:36:57.713927+00:00
-- url     : https://prove2.me/submissions/c2d6ecb4-16d6-4bfb-a380-471aee99a2ac

import Mathlib

set_option autoImplicit false

theorem solution (n lam a K θ L : ℝ) (hn : 1 < n) (hlam : 4 < lam) (hθ : 0 < θ)
    (hL : lam * θ ≤ L) (hK : a * Real.log n / Real.log (lam / 4) ≤ K) :
    4 * θ / L ≤ 4 / lam ∧ (4 / lam) ^ K ≤ n ^ (-a) := by
  have hlam0 : 0 < lam := by linarith
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL
  constructor
  · rw [div_le_div_iff₀ hL0 hlam0]; nlinarith
  · have h14 : (1 : ℝ) < lam / 4 := by rw [lt_div_iff₀ (by norm_num)]; linarith
    have hlog : 0 < Real.log (lam / 4) := Real.log_pos h14
    have hK' : a * Real.log n ≤ K * Real.log (lam / 4) := by
      rwa [div_le_iff₀ hlog] at hK
    have h4 : (0 : ℝ) < 4 / lam := by positivity
    rw [Real.rpow_def_of_pos h4, Real.rpow_def_of_pos (by linarith)]
    apply Real.exp_le_exp.mpr
    have : Real.log (4 / lam) = - Real.log (lam / 4) := by
      rw [← Real.log_inv, inv_div]
    rw [this]
    nlinarith
