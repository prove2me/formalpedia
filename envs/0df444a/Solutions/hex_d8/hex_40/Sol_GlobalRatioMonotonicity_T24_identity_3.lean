-- Prove2me | solution 3 for GlobalRatioMonotonicity.T24_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:33:47.498962+00:00
-- url     : https://prove2.me/submissions/a71c6366-302a-4e35-888b-abd88b839819

import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity

theorem solution (s c : Rat) :
    6 * (2 * s * c) - 2 * (3 * (2 * s * c) - 4 * (2 * s * c) * (2 * s * c) * (2 * s * c)) =
      64 * s * s * s * c * c * c := by
  grind
