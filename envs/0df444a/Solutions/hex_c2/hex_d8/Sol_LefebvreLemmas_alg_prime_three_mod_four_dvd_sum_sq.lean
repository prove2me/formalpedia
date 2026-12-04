-- Prove2me | solution 1 for LefebvreLemmas.alg_prime_three_mod_four_dvd_sum_sq
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:43:40.182498+00:00
-- url     : https://prove2.me/submissions/57f0e336-78c8-464e-9647-10b14079d6c5

import Mathlib

set_option autoImplicit false

theorem solution (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) (x y : ℤ)
    (h : (p : ℤ) ∣ x ^ 2 + y ^ 2) : (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y := by
  have key : ∀ a b : ZMod p, a ^ 2 + b ^ 2 = 0 → a = 0 := by
    intro a b hab
    by_contra ha
    have hsq : IsSquare (-1 : ZMod p) := ⟨b / a, by
      rw [div_mul_div_comm, eq_div_iff (mul_ne_zero ha ha)]
      linear_combination -hab⟩
    exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) hp3
  have hz : (x : ZMod p) ^ 2 + (y : ZMod p) ^ 2 = 0 := by
    have h' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h
    push_cast at h'
    exact h'
  refine ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp (key _ _ hz),
    (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp (key _ _ (by rw [add_comm]; exact hz))⟩
