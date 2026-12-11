-- Prove2me | solution 1 for CoadjointFlagSync.threshold_product_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T05:05:05.041014+00:00
-- url     : https://prove2.me/submissions/29ee2fc6-2b90-4f53-8061-508b5965e052

import Mathlib
import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5

theorem solution (D1 D2 : Int) :
    4 * ((D1 * D1) * (D2 * (D1 + D2)))
      = (2 * D2 * (D1 + D2)) * (2 * (D1 * D1)) := by ring
