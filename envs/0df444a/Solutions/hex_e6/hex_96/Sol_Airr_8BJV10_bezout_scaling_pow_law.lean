-- Prove2me | solution 1 for Airr_8BJV10.bezout_scaling_pow_law
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:37:36.571011+00:00
-- url     : https://prove2.me/submissions/fa783d90-57b7-400b-abcb-07eaee9b7d85

import Definitions.hex_98.hex_10.Def_BealCycle8_8BJV10

open Airr_8BJV10

theorem solution (g a b ell : Nat) :
    (g ^ a) ^ ell * (g ^ b) ^ 6 = g ^ (a * ell + 6 * b) ∧
    (g ^ a) ^ ell * (g ^ b) ^ 2 = g ^ (a * ell + 2 * b) := by
  constructor
  · rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add, Nat.mul_comm b 6]
  · rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add, Nat.mul_comm b 2]
