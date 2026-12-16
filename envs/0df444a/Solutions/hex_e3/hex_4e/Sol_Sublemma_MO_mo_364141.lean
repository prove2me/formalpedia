-- Prove2me | solution 1 for Sublemma.MO.mo_364141
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T19:31:07.846581+00:00
-- url     : https://prove2.me/submissions/14c22de2-08f9-4348-84a5-89d469a62d97

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false

theorem solution : ∀ C : ℝ,
    4 * (∫ ρ : ℝ in 0..1, (∫ r : ℝ in 0..ρ, r) ^ 2 / ρ) +
      (∫ r : ℝ in 0..1, r) ^ 2 ≤ C * (∫ r : ℝ in 0..1, r) → 1 ≤ C := by
  intro C hC
  have h1 : (∫ r : ℝ in (0 : ℝ)..1, r) = 1 / 2 := by
    norm_num [integral_id]
  have he : (fun ρ : ℝ => (∫ r : ℝ in (0 : ℝ)..ρ, r) ^ 2 / ρ) =
      (fun ρ : ℝ => ρ ^ 3 / 4) := by
    funext ρ
    rw [integral_id]
    by_cases hρ : ρ = 0
    · simp [hρ]
    · field_simp
      ring
  have h2 : (∫ ρ : ℝ in (0 : ℝ)..1, (∫ r : ℝ in 0..ρ, r) ^ 2 / ρ) = 1 / 16 := by
    rw [he]
    simp [div_eq_mul_inv, intervalIntegral.integral_mul_const, integral_pow]
    norm_num
  rw [h1, h2] at hC
  linarith
