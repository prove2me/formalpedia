-- Prove2me | solution 2 for GlobalRatioMonotonicity.T24_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T18:41:54.505756+00:00
-- url     : https://prove2.me/submissions/11a65e06-152f-44bf-b2bd-4c1d0eee221d

import Mathlib
import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity
theorem solution (s c : Rat) :
    6 * (2 * s * c) - 2 * (3 * (2 * s * c) - 4 * (2 * s * c) * (2 * s * c) * (2 * s * c)) =
      64 * s * s * s * c * c * c := by ring
