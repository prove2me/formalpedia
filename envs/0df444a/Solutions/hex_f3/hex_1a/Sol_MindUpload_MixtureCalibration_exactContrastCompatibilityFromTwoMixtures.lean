-- Prove2me | solution 1 for MindUpload.MixtureCalibration.exactContrastCompatibilityFromTwoMixtures
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T21:06:55.42677+00:00
-- url     : https://prove2.me/submissions/6c51a3c9-0d81-4608-bfa8-87851d82451a

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem solution (p q e f T : ℝ)
    (he : 0 ≤ e) (hf : 0 ≤ f) :
    (∃ x y : ℝ, x-y = T ∧ |p*x+(1-p)*y| ≤ e ∧ |q*x+(1-q)*y| ≤ f) ↔
    |(p-q)*T| ≤ e+f := by
  constructor
  · rintro ⟨x, y, hT, h1, h2⟩
    have hx : x = y + T := by linarith
    subst hx
    have e1 : p * (y + T) + (1 - p) * y = y + p * T := by ring
    have e2 : q * (y + T) + (1 - q) * y = y + q * T := by ring
    rw [e1] at h1; rw [e2] at h2
    have : (p - q) * T = (y + p * T) - (y + q * T) := by ring
    rw [this]
    calc |(y + p * T) - (y + q * T)| ≤ |y + p * T| + |y + q * T| := abs_sub _ _
      _ ≤ e + f := add_le_add h1 h2
  · intro h
    set s := (p - q) * T with hs
    have hs' := abs_le.mp h
    by_cases h1 : s ≤ e
    · by_cases h2 : -e ≤ s
      · refine ⟨s - p * T + T, s - p * T, by ring, ?_, ?_⟩
        · have : p * (s - p * T + T) + (1 - p) * (s - p * T) = s := by ring
          rw [this, abs_le]; constructor <;> linarith
        · have : q * (s - p * T + T) + (1 - q) * (s - p * T) = 0 := by rw [hs]; ring
          rw [this]; simpa using hf
      · refine ⟨-e - p * T + T, -e - p * T, by ring, ?_, ?_⟩
        · have : p * (-e - p * T + T) + (1 - p) * (-e - p * T) = -e := by ring
          rw [this, abs_le]; constructor <;> linarith
        · have : q * (-e - p * T + T) + (1 - q) * (-e - p * T) = -e - s := by rw [hs]; ring
          rw [this, abs_le]; constructor <;> linarith
    · refine ⟨e - p * T + T, e - p * T, by ring, ?_, ?_⟩
      · have : p * (e - p * T + T) + (1 - p) * (e - p * T) = e := by ring
        rw [this, abs_le]; constructor <;> linarith
      · have : q * (e - p * T + T) + (1 - q) * (e - p * T) = e - s := by rw [hs]; ring
        rw [this, abs_le]; constructor <;> linarith


