-- Prove2me | solution 1 for AllRLorentzKKTHamming.m8_bar_quartic_factorization
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T20:44:46.603026+00:00
-- url     : https://prove2.me/submissions/a8583bda-0ea8-45b1-9bf1-4f300b66f01a

import Definitions.hex_e7.hex_09.Def_AllRLorentzKKTHamming_89GTTT

open AllRLorentzKKTHamming
theorem solution (x s : Int) (hs : s * s = 2) :
    (x * x + 2 * s * x + s) * (x * x - 2 * s * x - s) =
      x * x * x * x - 8 * (x * x) - 8 * x - 2 := by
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
