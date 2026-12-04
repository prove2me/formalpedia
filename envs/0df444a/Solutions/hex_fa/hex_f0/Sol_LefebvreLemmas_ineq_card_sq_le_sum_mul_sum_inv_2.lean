-- Prove2me | solution 2 for LefebvreLemmas.ineq_card_sq_le_sum_mul_sum_inv
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:45:10.775478+00:00
-- url     : https://prove2.me/submissions/a3234629-e306-4401-babe-7d108ad8efaa

import Mathlib

set_option autoImplicit false

universe u

theorem solution {ι : Type u} (s : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ s, 0 < a i) :
    (s.card : ℝ) ^ 2 ≤ (∑ i ∈ s, a i) * ∑ i ∈ s, 1 / a i := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (a i))
    (fun i => 1 / Real.sqrt (a i))
  have e1 : ∑ i ∈ s, Real.sqrt (a i) * (1 / Real.sqrt (a i)) = s.card := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have := Real.sqrt_pos.2 (ha i hi)
    field_simp
    simp
  have e2 : ∑ i ∈ s, Real.sqrt (a i) ^ 2 = ∑ i ∈ s, a i :=
    Finset.sum_congr rfl fun i hi => Real.sq_sqrt (ha i hi).le
  have e3 : ∑ i ∈ s, (1 / Real.sqrt (a i)) ^ 2 = ∑ i ∈ s, 1 / a i :=
    Finset.sum_congr rfl fun i hi => by rw [div_pow, Real.sq_sqrt (ha i hi).le, one_pow]
  rw [e1, e2, e3] at h
  exact h
