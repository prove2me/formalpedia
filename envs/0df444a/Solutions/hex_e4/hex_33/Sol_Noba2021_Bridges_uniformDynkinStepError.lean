-- Prove2me | solution 1 for Noba2021.Bridges.uniformDynkinStepError
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:04:30.782863+00:00
-- url     : https://prove2.me/submissions/c575d378-b903-4087-aeec-3bb5e0bb0f6a

import Mathlib
open MeasureTheory Set Filter
set_option autoImplicit false

theorem solution (T w G : ℝ → ℝ) (A : ℝ → ℝ → ℝ)
    (q h K M : ℝ) (hh : 0 ≤ h) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hDynkin : ∀ x ≥ 0, T x-w x = ∫ s in (0:ℝ)..h, A x s)
    (hA : ∀ x ≥ 0, IntervalIntegrable (A x) volume 0 h)
    (herr : ∀ x ≥ 0, ∀ s ∈ Icc 0 h, A x s-G x ≤ K*M)
    (hHJB : ∀ x ≥ 0, G x ≤ q*w x) :
    ∀ x ≥ 0, T x-w x ≤ h*(q*w x+K*M) := by
  intro x hx
  rw [hDynkin x hx]
  calc
    _ ≤ ∫ s in (0:ℝ)..h, (q*w x+K*M) := by
      apply intervalIntegral.integral_mono_on hh (hA x hx) intervalIntegrable_const
      intro s hs
      linarith [herr x hx s hs,hHJB x hx]
    _ = _ := by simp [intervalIntegral.integral_const,smul_eq_mul] <;> ring
