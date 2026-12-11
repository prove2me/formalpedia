-- Prove2me | solution 1 for AllRLorentzKKTHamming.m8_bar_extremal_below_two_thirds
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T20:44:53.405654+00:00
-- url     : https://prove2.me/submissions/e579ea1e-5d71-4f30-9b5a-27c7035f1361

import Definitions.hex_e7.hex_09.Def_AllRLorentzKKTHamming_89GTTT

open AllRLorentzKKTHamming
theorem solution :
    (192 : Int) ^ 2 * 2 < 274 ^ 2 := by
  first
    | decide
    | omega
    | (intros; decide)
    | (intros; omega)
    | grind
    | (intros; simp only []; decide)
    | (simp only []; decide +kernel)
    | decide +kernel
    | (intros; grind)
