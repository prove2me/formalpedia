-- Prove2me | solution 1 for GlobalRatioMonotonicity.T12_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T17:43:50.374817+00:00
-- url     : https://prove2.me/submissions/b8cf3bad-4df1-4ff4-9b13-d20d4a8ad3df

import Mathlib

theorem solution (s : Rat) :
    3 * s - (3 * s - 4 * s * s * s) = 4 * s * s * s := by ring
