-- Prove2me | solution 2 for SunflowerBehrendV2.length_familyProduct
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:55:25.221164+00:00
-- url     : https://prove2.me/submissions/9ee7562c-2f73-4744-b60e-7ca16d37b5ba

import Definitions.hex_e6.hex_83.Def_SunflowerBehrendV2_96WSSE

open SunflowerBehrendV2 SunflowerBehrendV2.IntVec SunflowerBehrendV2.BitVecF2 IntVec BitVecF2

theorem solution (U : Nat) (F G : List (List Nat)) :
    (familyProduct U F G).length = F.length * G.length := by
  induction F with
  | nil => simp [familyProduct]
  | cons A rest ih =>
      simp only [familyProduct, List.flatMap_cons, List.length_append, List.length_map,
                 List.length_cons, Nat.succ_mul] at ih ⊢
      rw [ih, Nat.add_comm]
