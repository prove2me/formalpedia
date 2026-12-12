-- Prove2me | solution 2 for ShiftedSemigroupCore.listSum_append
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:01:01.83268+00:00
-- url     : https://prove2.me/submissions/35ebed3a-b756-4b23-a647-4317854bdf75

import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2

open ShiftedSemigroupCore

theorem solution (xs ys : List Nat) :
    listSum (xs ++ ys) = listSum xs + listSum ys := by
  induction xs with
  | nil => simp [listSum]
  | cons x xs ih => simp [listSum, ih, Nat.add_assoc]
