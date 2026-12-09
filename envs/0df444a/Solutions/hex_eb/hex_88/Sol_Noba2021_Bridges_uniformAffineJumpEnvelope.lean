-- Prove2me | solution 1 for Noba2021.Bridges.uniformAffineJumpEnvelope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T13:59:04.845459+00:00
-- url     : https://prove2.me/submissions/eeb19f94-4e2e-4e30-a195-c0531497d17f

import Mathlib
open MeasureTheory Set Filter
set_option autoImplicit false

theorem solution (f k : ℝ → ℝ) (x₀ r B C D : ℝ)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D) (hr : 0 ≤ r)
    (hf : ∀ x, |f x| ≤ B*|x|+C)
    (hk : ∀ x, |x-x₀| < r → |k x| ≤ D) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x z, |x-x₀| < r →
      |f (x+z)-f x-(if |z| < 1 then k x*z else 0)| ≤ K*(1+|z|) := by
  let S := r+|x₀|
  let K := B*(2*S+1)+2*C+D
  have hS : 0 ≤ S := add_nonneg hr (abs_nonneg _)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨K,hK,?_⟩
  intro x z hx
  have hX : |x| ≤ S := by
    calc
      _ = |(x-x₀)+x₀| := by rw [sub_add_cancel]
      _ ≤ |x-x₀| + |x₀| := abs_add_le _ _
      _ ≤ S := add_le_add hx.le le_rfl
  have hXz : |x+z| ≤ S+|z| := (abs_add_le _ _).trans (add_le_add hX le_rfl)
  have hterm : |(if |z| < 1 then k x*z else 0)| ≤ D*|z| := by
    split
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hk x hx) (abs_nonneg z)
    · rw [abs_zero]
      positivity
  have h1 := mul_le_mul_of_nonneg_left hX hB
  have h2 := mul_le_mul_of_nonneg_left hXz hB
  have h3 : B+D ≤ K := by dsimp [K]; nlinarith
  have h4 := mul_le_mul_of_nonneg_right h3 (abs_nonneg z)
  have h5 : 2*B*S+2*C ≤ K := by dsimp [K]; nlinarith
  calc
    _ ≤ |f (x+z)-f x| + |(if |z| < 1 then k x*z else 0)| := abs_sub _ _
    _ ≤ (|f (x+z)|+|f x|) + D*|z| := add_le_add (abs_sub _ _) hterm
    _ ≤ K*(1+|z|) := by linarith [hf x,hf (x+z),h1,h2,h4,h5]
