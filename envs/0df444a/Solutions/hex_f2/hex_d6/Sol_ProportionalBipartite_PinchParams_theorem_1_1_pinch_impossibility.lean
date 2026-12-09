-- Prove2me | solution 1 for ProportionalBipartite.PinchParams.theorem_1_1_pinch_impossibility
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T14:44:17.631594+00:00
-- url     : https://prove2.me/submissions/55c1a0a0-c05b-4e50-91ba-6ef4a14d7199

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem solution (P : PinchParams) (j : Nat) (hj : j ≤ P.q) :
    2 * (P.q - j) + P.p ≠ P.b := by
  unfold PinchParams.q PinchParams.p PinchParams.b
  have h2 : 2 ≤ P.pow2 := by unfold PinchParams.pow2; rw [Nat.pow_succ]; have := Nat.one_le_two_pow (n := P.r); omega
  intro h
  have e : P.pow2 * (2 * P.v + 1) = (P.pow2 - 1) * (2 * P.v + 1) + (2 * P.v + 1) := by
    rw [Nat.sub_mul, Nat.one_mul]; have : 2 * P.v + 1 ≤ P.pow2 * (2 * P.v + 1) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  omega
