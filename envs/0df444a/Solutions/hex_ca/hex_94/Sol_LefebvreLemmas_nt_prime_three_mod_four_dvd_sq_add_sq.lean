-- Prove2me | solution 1 for LefebvreLemmas.nt_prime_three_mod_four_dvd_sq_add_sq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:48:43.652344+00:00
-- url     : https://prove2.me/submissions/6d235fc8-00c7-4546-bed3-46f13b3e1059

import Mathlib

set_option autoImplicit false
theorem solution (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) (a b : ℤ) (h : (p : ℤ) ∣ a ^ 2 + b ^ 2) :
    (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b := by
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h
  push_cast at hz
  have he : (a : ZMod p) ^ 2 = -(b : ZMod p) ^ 2 := eq_neg_of_add_eq_zero_left hz
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨by_contra fun ha => ZMod.mod_four_ne_three_of_sq_eq_neg_sq ha he hp,
    by_contra fun hb => ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hb he hp⟩
