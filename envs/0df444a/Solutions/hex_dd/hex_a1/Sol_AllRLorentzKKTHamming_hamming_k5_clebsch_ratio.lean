-- Prove2me | solution 1 for AllRLorentzKKTHamming.hamming_k5_clebsch_ratio
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T20:44:58.66301+00:00
-- url     : https://prove2.me/submissions/06472e54-30f6-4350-9964-bca2c4456b30

import Definitions.hex_e7.hex_09.Def_AllRLorentzKKTHamming_89GTTT

open AllRLorentzKKTHamming
theorem solution :
    (2 : Int) * 9 > 16 ∧ (16 : Int) * 9 = 144 := by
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
