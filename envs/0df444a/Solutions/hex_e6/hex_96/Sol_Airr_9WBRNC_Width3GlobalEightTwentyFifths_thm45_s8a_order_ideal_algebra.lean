-- Prove2me | solution 1 for Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm45_s8a_order_ideal_algebra
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T08:51:56.520302+00:00
-- url     : https://prove2.me/submissions/56eddc89-20b1-4b93-88ee-ad0974afb960

import Mathlib

theorem solution (q z y qbc : Int) :
    (1 - q) * qbc + (q - (1 - q) * z) * y + (1 - q) * (y + qbc)
    = y + (1 - q) * (2 * qbc - z * y) := by
  ring
