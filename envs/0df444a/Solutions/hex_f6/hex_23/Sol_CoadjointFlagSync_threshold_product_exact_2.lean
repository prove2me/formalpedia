-- Prove2me | solution 2 for CoadjointFlagSync.threshold_product_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T05:51:14.605147+00:00
-- url     : https://prove2.me/submissions/5b9bf1ee-ef82-46b3-a96e-e1c0320ce1b6

import Mathlib.Tactic
import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5
theorem solution (D1 D2 : Int) :
    4 * ((D1 * D1) * (D2 * (D1 + D2)))
      = (2 * D2 * (D1 + D2)) * (2 * (D1 * D1)) := by ring
