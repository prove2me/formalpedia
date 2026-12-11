-- Prove2me | solution 1 for SchmidtHolonomyMatching.T21_c5_d2_numerical_corridor
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T07:36:35.675065+00:00
-- url     : https://prove2.me/submissions/7ee043d8-df31-4af2-824a-85133dbd743a

import Mathlib.Tactic

theorem solution :
    ((141 : Int) * 141 < 2 * 100 * 100) ∧ ((5 : Int) * 100 * 100 < 224 * 224) := by norm_num
