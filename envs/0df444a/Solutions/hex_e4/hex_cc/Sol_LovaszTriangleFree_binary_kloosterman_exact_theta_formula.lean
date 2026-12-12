-- Prove2me | solution 1 for LovaszTriangleFree.binary_kloosterman_exact_theta_formula
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:42:29.995562+00:00
-- url     : https://prove2.me/submissions/2b5d3841-b730-442c-bfc3-3121e822d4be

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Definitions.hex_2b.hex_c5.Def_LovaszTriangleFree_830A0G

open LovaszTriangleFree LovaszTriangleFree.F4

theorem solution (k : Nat) (_hk : 1 ≤ k) :
    (2 ^ (k + 1) - 1) + (4 ^ k + 1) = 2 ^ k * (2 ^ k + 2) := by
  have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
  have h4 : (4:Nat) ^ k = 2 ^ k * 2 ^ k := by
    rw [← Nat.mul_pow]
  rw [h4, Nat.pow_succ]; rw [Nat.mul_add, Nat.mul_two]; omega