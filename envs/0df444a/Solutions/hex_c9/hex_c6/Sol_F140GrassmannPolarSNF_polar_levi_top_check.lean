-- Prove2me | solution 1 for F140GrassmannPolarSNF.polar_levi_top_check
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T23:40:00.969436+00:00
-- url     : https://prove2.me/submissions/94559182-bebe-4489-9037-2bc58f135d57

import Mathlib.Tactic

theorem solution :
    (3 * 15 : Int) = 45 ∧ (4 * 40 : Int) = 160 ∧ (3 * 45 : Int) = 135 := by
  norm_num
