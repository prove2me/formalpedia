-- Prove2me | solution 1 for SubtractionSolitonCore.sg2Even_periodic
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:51:07.046995+00:00
-- url     : https://prove2.me/submissions/45437c22-3d3c-4357-b0dc-8b00aaf723c1

import Definitions.hex_af.hex_8a.Def_SubtractionSolitonCore_9KNB78

open SubtractionSolitonCore

theorem solution (k n : Nat) :
    sg2Even k (n + (2 * k + 1)) = sg2Even k n := by
  unfold sg2Even
  simp [Nat.add_mod_right]
