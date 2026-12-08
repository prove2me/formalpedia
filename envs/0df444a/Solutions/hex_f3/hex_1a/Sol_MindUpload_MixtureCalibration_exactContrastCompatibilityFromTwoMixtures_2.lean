-- Prove2me | solution 2 for MindUpload.MixtureCalibration.exactContrastCompatibilityFromTwoMixtures
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-08T21:20:36.206898+00:00
-- url     : https://prove2.me/submissions/e0b83c52-d24d-4189-b34f-9decd5d18563

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem solution (p q e f T : ℝ)
    (he : 0 ≤ e) (hf : 0 ≤ f) :
    (∃ x y : ℝ, x - y = T ∧ |p * x + (1 - p) * y| ≤ e ∧ |q * x + (1 - q) * y| ≤ f) ↔
    |(p - q) * T| ≤ e + f := by
  constructor
  · rintro ⟨x, y, hxy, hx, hy⟩
    have hdiff : (p - q) * T = (p * x + (1 - p) * y) - (q * x + (1 - q) * y) := by
      rw [← hxy]; ring
    rw [hdiff]
    calc |(p * x + (1 - p) * y) - (q * x + (1 - q) * y)|
        ≤ |p * x + (1 - p) * y| + |q * x + (1 - q) * y| := abs_sub _ _
      _ ≤ e + f := add_le_add hx hy
  · intro h
    have h1 : (p - q) * T ≤ e + f := le_trans (le_abs_self _) h
    have h2 : -((p - q) * T) ≤ e + f := le_trans (neg_le_abs _) h
    -- Choose y as the larger of the two lower endpoints.
    set y := max (-e - p * T) (-f - q * T) with hy_def
    refine ⟨y + T, y, by ring, ?_, ?_⟩
    · -- |p*(y+T)+(1-p)*y| = |y + p*T| ≤ e
      have h_eq : p * (y + T) + (1 - p) * y = y + p * T := by ring
      rw [h_eq]
      rw [abs_le]
      constructor
      · -- -e ≤ y + p*T : since y ≥ -e - p*T
        have : -e - p * T ≤ y := le_max_left _ _
        linarith
      · -- y + p*T ≤ e : y ≤ e - p*T, check both candidates
        have hyle : y ≤ e - p * T := by
          rw [hy_def]
          apply max_le
          · linarith
          · linarith
        linarith
    · have h_eq : q * (y + T) + (1 - q) * y = y + q * T := by ring
      rw [h_eq]
      rw [abs_le]
      constructor
      · have : -f - q * T ≤ y := le_max_right _ _
        linarith
      · have hyle : y ≤ f - q * T := by
          rw [hy_def]
          apply max_le
          · linarith
          · linarith
        linarith
