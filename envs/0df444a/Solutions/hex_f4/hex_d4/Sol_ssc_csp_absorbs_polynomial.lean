-- Prove2me | solution 1 for ssc_csp_absorbs_polynomial
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:00.893515+00:00
-- url     : https://prove2.me/submissions/9691d0cc-8425-434e-a909-28aae529a54f

import Definitions.hex_69.hex_63.Def_SscTensor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity


theorem solution (n d : ℕ) (hn : 2 ≤ n) :
    (((n+2:ℕ):ℝ)^d) ≤ (2:ℝ)^((32 * (d:ℝ)) * Ssc.cspExponent n) := by
  let x := (n:ℝ)
  let L := Real.logb 2 x
  have h2 : (2:ℝ) ≤ x := by dsimp [x]; exact_mod_cast hn
  have px : 0 < x := by linarith
  have root := Real.sqrt_nonneg x
  have sqroot := Real.sq_sqrt px.le
  have l1 : 1 ≤ L := by
    calc
      1 = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ _ := Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2
  have lb : L ≤ 4 * Real.sqrt x := by
    change Real.log x / Real.log 2 ≤ _
    apply (div_le_iff₀ (Real.log_pos (by norm_num))).2
    have lelog := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 px)
    rw [Real.log_sqrt px.le] at lelog
    nlinarith [mul_nonneg root (show 0 ≤ Real.log 2 - 1/2 by linarith [Real.log_two_gt_d9])]
  have ll : L * Real.sqrt L ≤ 16*x := by
    have rootL := Real.sqrt_nonneg L
    have sqL := Real.sq_sqrt (by linarith : 0 ≤ L)
    have self : Real.sqrt L ≤ L := by nlinarith [sq_nonneg (Real.sqrt L - 1)]
    have first := mul_le_mul_of_nonneg_left self (by linarith : 0 ≤ L)
    have second := mul_self_le_mul_self (by linarith : 0 ≤ L) lb
    nlinarith
  have plog : Real.logb 2 (x+2) ≤ 2*L := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
      (show 0 < x+2 by linarith) (show x+2 ≤ x^2 by nlinarith [sq_nonneg (x-2)])
    simpa [Real.logb_pow, L] using h
  have E : Real.logb 2 (x+2) ≤ 32 * Ssc.cspExponent n := by
    change Real.logb 2 (x+2) ≤ 32*(x / Real.sqrt L)
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (Real.sqrt_pos.2 (by linarith))).2
    nlinarith [mul_le_mul_of_nonneg_right plog (Real.sqrt_nonneg L)]
  push_cast
  change (x+2)^d ≤ _
  have back := Real.rpow_logb (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) ≠ 1)
    (show 0 < x+2 by linarith)
  calc
    _ = (2:ℝ)^(Real.logb 2 (x+2)*(d:ℝ)) := by
      rw [Real.rpow_mul (by norm_num), back, Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by nlinarith [mul_le_mul_of_nonneg_right E (show (0:ℝ) ≤ d by positivity)])
