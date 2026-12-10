-- Prove2me | solution 1 for BrauerEPRMatching.star_monogamy_coincide_d2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T05:59:42.897545+00:00
-- url     : https://prove2.me/submissions/16c76780-72ae-4d2d-beae-e8098b619346

import Mathlib.Tactic

theorem solution (k : Int) :
    k + (2 - 1) = k + 1 := by
  ring
