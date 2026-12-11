-- Prove2me | solution 1 for ParityEntropyCodeV3.xor_add_pow2_low
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-11T14:00:55.061618+00:00
-- url     : https://prove2.me/submissions/e5e3bec4-f2d3-47d9-91db-b7348a9c94ef

import Init.Data.Nat.Bitwise.Lemmas

private theorem p2m_xor_pow_eq_add (k x : Nat) (hx : x < 2 ^ k) :
    x ^^^ (2 ^ k) = x + 2 ^ k := by
  rw [← Nat.or_two_pow_eq_add_of_lt hx]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_two_pow]
  by_cases h : k = i
  · subst i
    simp [Nat.testBit_lt_two_pow hx]
  · simp [h]

theorem solution (k i x : Nat) (hi : i < k) (hx : x < 2 ^ k) :
    (x + 2 ^ k) ^^^ (1 <<< i) = (x ^^^ (1 <<< i)) + 2 ^ k := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hmask : 2 ^ i < 2 ^ k := Nat.pow_lt_pow_right (by decide) hi
  have hbound : x ^^^ (2 ^ i) < 2 ^ k := Nat.xor_lt_two_pow hx hmask
  rw [← p2m_xor_pow_eq_add k x hx, ← p2m_xor_pow_eq_add k _ hbound,
    Nat.xor_assoc, Nat.xor_comm (2 ^ k) (2 ^ i), ← Nat.xor_assoc]
