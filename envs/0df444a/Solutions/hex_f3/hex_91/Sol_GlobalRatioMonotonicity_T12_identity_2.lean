-- Prove2me | solution 2 for GlobalRatioMonotonicity.T12_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:33:19.394426+00:00
-- url     : https://prove2.me/submissions/21814bf9-32b3-47dd-a687-1ea7edc6601f

import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity

theorem solution (s : Rat) :
    3 * s - (3 * s - 4 * s * s * s) = 4 * s * s * s := by
  grind
