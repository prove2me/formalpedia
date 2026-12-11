-- Prove2me | solution 1 for GlobalRatioMonotonicity.T13_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:33:30.95374+00:00
-- url     : https://prove2.me/submissions/f71de4ae-e291-4be6-8565-b1447cd78b6a

import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity

theorem solution (s c : Rat) (hpyth : s * s + c * c = 1) :
    4 * (2 * s * c) - 2 * (4 * s * c * (2 * c * c - 1)) = 16 * s * s * s * c := by
  grind
