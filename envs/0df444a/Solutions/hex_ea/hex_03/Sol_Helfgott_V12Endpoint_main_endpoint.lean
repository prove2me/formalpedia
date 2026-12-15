-- Prove2me | solution 1 for Helfgott.V12Endpoint.main_endpoint
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T23:21:40.893881+00:00
-- url     : https://prove2.me/submissions/b26c77dd-2710-4dc8-bee0-4091287974ec

import Mathlib
import Definitions.hex_8f.hex_86.Def_ABCleanBridgeV12

open Real
open TernaryGoldbach.MinorArcs

set_option maxHeartbeats 4000000

theorem solution {L a b u₁ u₂ m : ℝ}
    (ha : 15.6 ≤ a) (haL : a ≤ L) (hLb : L ≤ b)
    (h₁ : Real.log (b - 1.7917) ≤ u₁)
    (h₂ : Real.log (b - 6.0119) ≤ u₂)
    (hm₀ : 0 ≤ m)
    (hm : 12 * (1.7882 * u₁ + 0.9549) *
      ((b - 8.09) + (b - 1.0986) * (u₂ - 0.732)) *
      (0.15107 * (b - 8.09) + 0.0501) ≤ m ^ 2) :
    √(12 * a1F0 L * a1X0 L * a1B0 L) ≤ m := by
  have hb : 15.6 ≤ b := ha.trans (haL.trans hLb)
  have hF : a1F0 L ≤ 1.7882 * u₁ + 0.9549 := by
    unfold a1F0
    have h := Real.log_le_log (by linarith : (0 : ℝ) < L - 1.7917)
      (show L - 1.7917 ≤ b - 1.7917 by linarith)
    linarith
  have hF₀ : 0 ≤ a1F0 L := by
    unfold a1F0
    have h := Real.log_nonneg (show (1 : ℝ) ≤ L - 1.7917 by linarith)
    positivity
  have hG₀ : 0 ≤ a1G L := by
    unfold a1G
    have h : 1 ≤ Real.log (L - 6.0119) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    linarith
  have hG : a1G L ≤ u₂ - 0.732 := by
    unfold a1G
    have h := Real.log_le_log (by linarith : (0 : ℝ) < L - 6.0119)
      (show L - 6.0119 ≤ b - 6.0119 by linarith)
    linarith
  have hX : a1X0 L ≤ (b - 8.09) + (b - 1.0986) * (u₂ - 0.732) := by
    unfold a1X0
    have h := mul_le_mul (show L - 1.0986 ≤ b - 1.0986 by linarith) hG hG₀
      (by linarith : (0 : ℝ) ≤ b - 1.0986)
    linarith
  have hX₀ : 0 ≤ a1X0 L := by
    unfold a1X0
    exact add_nonneg (by linarith) (mul_nonneg (by linarith) hG₀)
  have hB : a1B0 L ≤ 0.15107 * (b - 8.09) + 0.0501 := by
    unfold a1B0
    linarith
  have hB₀ : 0 ≤ a1B0 L := by
    unfold a1B0
    linarith
  have hFu₀ : 0 ≤ 1.7882 * u₁ + 0.9549 := hF₀.trans hF
  have hXu₀ : 0 ≤ (b - 8.09) + (b - 1.0986) * (u₂ - 0.732) := hX₀.trans hX
  rw [Real.sqrt_le_left hm₀]
  calc
    12 * a1F0 L * a1X0 L * a1B0 L ≤
        12 * (1.7882 * u₁ + 0.9549) *
          ((b - 8.09) + (b - 1.0986) * (u₂ - 0.732)) *
          (0.15107 * (b - 8.09) + 0.0501) := by
      apply mul_le_mul _ hB hB₀
        (mul_nonneg (mul_nonneg (by norm_num) hFu₀) hXu₀)
      apply mul_le_mul _ hX hX₀ (mul_nonneg (by norm_num) hFu₀)
      exact mul_le_mul_of_nonneg_left hF (by norm_num)
    _ ≤ m ^ 2 := hm

#print axioms solution
