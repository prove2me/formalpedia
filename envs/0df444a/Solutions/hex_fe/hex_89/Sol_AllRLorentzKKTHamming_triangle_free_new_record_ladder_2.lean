-- Prove2me | solution 2 for AllRLorentzKKTHamming.triangle_free_new_record_ladder
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:49:02.478523+00:00
-- url     : https://prove2.me/submissions/a56abf60-bab5-4517-8bb8-b413023c6dfb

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
    2 * 1000000 < 3 * 666885 := by decide
