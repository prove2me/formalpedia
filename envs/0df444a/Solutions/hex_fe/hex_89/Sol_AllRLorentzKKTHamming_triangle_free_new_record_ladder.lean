-- Prove2me | solution 1 for AllRLorentzKKTHamming.triangle_free_new_record_ladder
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T20:44:54.53912+00:00
-- url     : https://prove2.me/submissions/293869f7-b9f2-4073-b4e8-dda5a29b8f58

import Definitions.hex_e7.hex_09.Def_AllRLorentzKKTHamming_89GTTT

open AllRLorentzKKTHamming
theorem solution :
    1 * 10000 < 2 * 5236 ∧
    5236 < 5337 ∧
    5337 * 16 < 10000 * 9 ∧
    9 * 25 < 16 * 16 ∧
    16 * 1000000 < 25 * 641088 ∧
    641088 < 657858 ∧
    3 * 657858 < 2 * 1000000 ∧
    2 * 1000000 < 3 * 666885 := by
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
