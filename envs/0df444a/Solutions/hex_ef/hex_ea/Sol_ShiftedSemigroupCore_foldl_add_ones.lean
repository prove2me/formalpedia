-- Prove2me | solution 1 for ShiftedSemigroupCore.foldl_add_ones
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:03:56.972787+00:00
-- url     : https://prove2.me/submissions/67e4ea7b-90df-492e-9f2c-8aa80be56106

import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2

open ShiftedSemigroupCore

theorem solution (d : Nat) (c : Nat → Nat) : ∀ m : Nat,
    (List.range m).foldl (fun acc j => acc + (c j + 1) * d ^ j) 0 =
    (List.range m).foldl (fun acc j => acc + c j * d ^ j) 0 + geomSpan d m := by
  intro m
  induction m with
  | zero => simp [geomSpan]
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, geomSpan]
    rw [ih, Nat.succ_mul]
    omega
