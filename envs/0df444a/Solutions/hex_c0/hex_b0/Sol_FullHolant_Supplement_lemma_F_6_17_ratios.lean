-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_17_ratios
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:11:21.550627+00:00
-- url     : https://prove2.me/submissions/de9ac291-fc3b-44d8-b792-0a0cb1d97100

import Mathlib

set_option autoImplicit false

theorem solution
    (N m : ℕ) (r s : ℂ) (hr : ((-1) ^ m * r) ^ N = 1) (hs : s ^ N = 1) :
    ((-1) ^ (m + 1) * (-s * r)) ^ N = 1 ∧ ((-1) ^ (m + 1) * (-r / s)) ^ N = 1 ∧
    (∀ (n : ℕ) (r' : ℂ), ((-1) ^ n * r') ^ N = 1 →
      ∀ e f : ℤ, (e = 1 ∨ e = -1) → (f = 1 ∨ f = -1) →
        ((-1) ^ (m + n + 1) * (-(s ^ e) * r * r' ^ f)) ^ N = 1) := by
  have key : ∀ (z : ℂ) (k : ℕ), ((-1) ^ k * z) ^ N = 1 → ((-1) ^ k * z⁻¹) ^ N = 1 := by
    intro z k hz
    have : ((-1) ^ k * z⁻¹) = ((-1) ^ k * z)⁻¹ := by
      rw [mul_inv, ← inv_pow, inv_neg, inv_one]
    rw [this, inv_pow, hz, inv_one]
  have hsi : (s⁻¹) ^ N = 1 := by rw [inv_pow, hs, inv_one]
  refine ⟨?_, ?_, ?_⟩
  · have : (-1 : ℂ) ^ (m + 1) * (-s * r) = s * ((-1) ^ m * r) := by ring
    rw [this, mul_pow, hs, hr, one_mul]
  · have : (-1 : ℂ) ^ (m + 1) * (-r / s) = s⁻¹ * ((-1) ^ m * r) := by
      rw [div_eq_mul_inv]; ring
    rw [this, mul_pow, hsi, hr, one_mul]
  · intro n r' hr' e f he hf
    have hse : (s ^ e) ^ N = 1 := by
      rcases he with rfl | rfl
      · simpa using hs
      · simpa using hsi
    have hrf : ((-1) ^ n * r' ^ f) ^ N = 1 := by
      rcases hf with rfl | rfl
      · simpa using hr'
      · simpa using key r' n hr'
    have : (-1 : ℂ) ^ (m + n + 1) * (-(s ^ e) * r * r' ^ f) =
        s ^ e * ((-1) ^ m * r) * ((-1) ^ n * r' ^ f) := by ring
    rw [this, mul_pow, mul_pow, hse, hr, hrf, one_mul, one_mul]
