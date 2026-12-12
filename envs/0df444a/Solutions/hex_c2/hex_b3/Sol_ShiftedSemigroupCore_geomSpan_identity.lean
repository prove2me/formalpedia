-- Prove2me | solution 1 for ShiftedSemigroupCore.geomSpan_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:03:29.326941+00:00
-- url     : https://prove2.me/submissions/a2c4c1cd-c1ad-44cf-9ed9-388dfa28f9e8

import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2

open ShiftedSemigroupCore

theorem solution (d : Nat) (hd : 1 ≤ d) : ∀ m : Nat,
    (d - 1) * geomSpan d m + 1 = d ^ m := by
  intro m
  induction m with
  | zero => simp [geomSpan]
  | succ m ih =>
    simp only [geomSpan, Nat.mul_add, Nat.pow_succ]
    have hmul : d ^ m * d = d ^ m * (d - 1) + d ^ m := by
      have h := Nat.mul_add (d ^ m) (d - 1) 1
      have hd1 : d - 1 + 1 = d := by omega
      rw [hd1, Nat.mul_one] at h
      exact h
    have hcomm : (d - 1) * d ^ m = d ^ m * (d - 1) := Nat.mul_comm _ _
    omega
