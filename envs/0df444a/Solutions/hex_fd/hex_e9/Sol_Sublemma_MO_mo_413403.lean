-- Prove2me | solution 1 for Sublemma.MO.mo_413403
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T19:32:55.967613+00:00
-- url     : https://prove2.me/submissions/5c08d920-5543-4bc0-a308-466ed666e95c

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false

theorem solution : ∀ (a z₀ : ℂ) (lo hi : ℝ) (f : ℝ → ℂ) (_hz : (∫ t in lo..hi, Complex.exp (a * ((t : ℂ) - z₀)) * f t) = 0),
    ∀ z : ℂ, (∫ t in lo..hi, Complex.exp (a * ((t : ℂ) - z)) * f t) = 0 := by
  intro a z₀ lo hi f hz z
  have e : ∀ t : ℝ, Complex.exp (a * ((t : ℂ) - z)) * f t =
      Complex.exp (a * (z₀ - z)) * (Complex.exp (a * ((t : ℂ) - z₀)) * f t) := by
    intro t
    rw [← mul_assoc, ← Complex.exp_add]; congr 2; ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, hz, mul_zero]
