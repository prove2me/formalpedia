-- Prove2me | solution 1 for GlobalRatioMonotonicity.T24_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T18:37:48.924268+00:00
-- url     : https://prove2.me/submissions/9ea4dd25-c7ca-42cc-854d-8285537bc55d

import Mathlib
import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity

theorem solution (s c : Rat) :
    6 * (2 * s * c) - 2 * (3 * (2 * s * c) - 4 * (2 * s * c) * (2 * s * c) * (2 * s * c)) =
      64 * s * s * s * c * c * c := by ring
