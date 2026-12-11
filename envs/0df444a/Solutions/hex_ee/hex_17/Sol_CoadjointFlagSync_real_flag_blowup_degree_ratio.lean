-- Prove2me | solution 1 for CoadjointFlagSync.real_flag_blowup_degree_ratio
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T06:51:28.899072+00:00
-- url     : https://prove2.me/submissions/a120314f-17c1-490c-a0d6-5d04fe7e1c19

import Mathlib
import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5

theorem solution (m : Int) (hm : 1 ≤ m) :
    5 * (3 * m - 1) = 3 * (5 * m) - 5 ∧ 0 < 5 * m ∧ 0 < 3 * m - 1 := by
  refine ⟨by ring, by omega, by omega⟩
