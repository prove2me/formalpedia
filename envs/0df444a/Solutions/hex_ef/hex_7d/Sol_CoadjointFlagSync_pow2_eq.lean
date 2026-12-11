-- Prove2me | solution 1 for CoadjointFlagSync.pow2_eq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:57:27.658356+00:00
-- url     : https://prove2.me/submissions/afc20b5b-f01f-4d24-8a50-2cf5e3fdd281

import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5

theorem solution (x : Int) : x ^ 2 = x * x := by
  simp [Int.pow_succ, Int.pow_zero]
