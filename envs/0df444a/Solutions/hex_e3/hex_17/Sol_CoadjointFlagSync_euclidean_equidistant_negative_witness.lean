-- Prove2me | solution 1 for CoadjointFlagSync.euclidean_equidistant_negative_witness
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T06:53:15.687528+00:00
-- url     : https://prove2.me/submissions/234fb469-37a9-4c1e-9a54-c3efdfbbf71f

import Mathlib
import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5

theorem solution :
    2 * 4 * (4 * 4 - 32 : Int) = -128 ∧ (-128 : Int) < 0 := by
  norm_num
