-- Prove2me | solution 1 for AllRLorentzKKTHamming.krawtchouk_period3_two_thirds_identity
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T20:44:59.606929+00:00
-- url     : https://prove2.me/submissions/573e6d9e-1e45-4fe4-b36f-743ce73b8972

import Definitions.hex_e7.hex_09.Def_AllRLorentzKKTHamming_89GTTT

open AllRLorentzKKTHamming
theorem solution :
    3 * ((2 : Int) ^ 2) = 2 * (2 ^ 2 + (-1) ^ 2 + (-1) ^ 2) := by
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
