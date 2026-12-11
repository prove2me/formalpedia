-- Prove2me | solution 1 for AllRLorentzKKTHamming.unweighted_k4_free_ordering
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T20:44:48.664927+00:00
-- url     : https://prove2.me/submissions/f963c416-3493-4f94-be97-2a49381a2a1b

import Definitions.hex_e7.hex_09.Def_AllRLorentzKKTHamming_89GTTT

open AllRLorentzKKTHamming
theorem solution :
    (663993 : Int) < 665029 ∧ 3 * (665029 : Int) < 2 * 1000000 := by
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
