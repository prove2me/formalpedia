-- Prove2me | solution 1 for ShiftedSemigroupCore.listSum_append
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T07:16:51.193313+00:00
-- url     : https://prove2.me/submissions/073c58e8-45ca-4f67-93ec-d16b90db44a3

import Mathlib
import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2

open ShiftedSemigroupCore

theorem solution (xs ys : List Nat) :
    listSum (xs ++ ys) = listSum xs + listSum ys := by
  induction xs with
  | nil => simp [listSum]
  | cons x t ih => simp [listSum, ih]; omega
