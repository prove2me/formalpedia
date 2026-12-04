-- Prove2me | solution 1 for LefebvreLemmas.nt_prime_dvd_pow_prime_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:49:10.76716+00:00
-- url     : https://prove2.me/submissions/cef9e934-6c10-42dd-9efc-920c6b8e948f

import Mathlib

set_option autoImplicit false
theorem solution (p q : ℕ) (a : ℤ) (hp : p.Prime) (hq : q.Prime) (h : (q : ℤ) ∣ a ^ p - 1)
    (h1 : ¬ (q : ℤ) ∣ a - 1) : q % p = 1 := by
  letI : Fact q.Prime := ⟨hq⟩
  letI : Fact p.Prime := ⟨hp⟩
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h
  push_cast at hz
  have he : (a : ZMod q) ^ p = 1 := sub_eq_zero.mp hz
  have hn : (a : ZMod q) ≠ 1 := by
    intro ha
    apply h1
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
    simp [ha]
  have h0 : (a : ZMod q) ≠ 0 := by
    intro ha
    simp [ha, zero_pow hp.ne_zero] at he
  have hd := ZMod.orderOf_dvd_card_sub_one h0
  rw [orderOf_eq_prime he hn] at hd
  have hm := (Nat.modEq_iff_dvd' hq.one_le).2 hd
  simpa [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] using hm.symm
