-- Prove2me | solution 2 for ParityEntropyCodeV3.xor_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:58:12.188866+00:00
-- url     : https://prove2.me/submissions/04cef01e-f968-4dfe-a0a4-c3a089816714

import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5

open ParityEntropyCodeV3

theorem solution (a b : Nat) : (a ^^^ b = 0) ↔ a = b := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    have hi : (a ^^^ b).testBit i = false := by rw [h]; simp
    rw [Nat.testBit_xor] at hi
    cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp [ha, hb] at hi ⊢
  · intro h; subst h; exact Nat.xor_self a
