-- Prove2me | solution 1 for SunflowerBehrendV2.length_familyProduct
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:53:18.671463+00:00
-- url     : https://prove2.me/submissions/98fab7b6-662a-41ea-90ff-c98692c87698

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.List.Basic
import Definitions.hex_e6.hex_83.Def_SunflowerBehrendV2_96WSSE

open SunflowerBehrendV2 SunflowerBehrendV2.IntVec SunflowerBehrendV2.BitVecF2 IntVec BitVecF2

theorem solution (U : Nat) (F G : List (List Nat)) :
    (familyProduct U F G).length = F.length * G.length := by
  unfold familyProduct
  induction F with
  | nil => simp
  | cons A F ih => simp [List.flatMap_cons, ih, Nat.succ_mul, Nat.add_comm]
