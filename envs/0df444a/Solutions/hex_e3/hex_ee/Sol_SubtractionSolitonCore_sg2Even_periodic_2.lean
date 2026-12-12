-- Prove2me | solution 2 for SubtractionSolitonCore.sg2Even_periodic
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:53:12.819475+00:00
-- url     : https://prove2.me/submissions/f1b9fdf5-5f94-4ca0-9e9f-869b87c7999e

import Definitions.hex_af.hex_8a.Def_SubtractionSolitonCore_9KNB78

open SubtractionSolitonCore

theorem solution (k n : Nat) :
    sg2Even k (n + (2 * k + 1)) = sg2Even k n := by
  unfold sg2Even
  simp [Nat.add_mod_right]
