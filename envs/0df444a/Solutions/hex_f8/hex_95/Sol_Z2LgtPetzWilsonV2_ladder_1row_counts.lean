-- Prove2me | solution 1 for Z2LgtPetzWilsonV2.ladder_1row_counts
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:21:50.344204+00:00
-- url     : https://prove2.me/submissions/c626d655-901a-443e-bd32-9e8d1133e463

import Definitions.hex_32.hex_8b.Def_Z2LgtPetzWilsonV2_9GV8T9

open Z2LgtPetzWilsonV2

theorem solution (Lx : Nat) :
    numLinks Lx 1 = 3 * Lx + 1 ∧
    numVerts Lx 1 = 2 * Lx + 2 ∧
    numPlaquettes Lx 1 = Lx := by
  unfold numLinks numLinksH numLinksV numVerts numPlaquettes
  omega
