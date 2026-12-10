-- Prove2me | solution 1 for BrauerEPRMatching.theta_matching_surplus_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T06:01:17.930197+00:00
-- url     : https://prove2.me/submissions/9af2dd4d-a0a0-4bb2-999c-ec3b8f313386

import Mathlib.Tactic

theorem solution (d : Int) :
    2 * (d * d + d - 1) - (d + 1) * (2 * d - 1) = d - 1 := by ring
