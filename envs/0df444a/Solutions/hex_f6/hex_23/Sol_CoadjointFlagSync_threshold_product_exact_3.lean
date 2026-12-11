-- Prove2me | solution 3 for CoadjointFlagSync.threshold_product_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:31:23.35248+00:00
-- url     : https://prove2.me/submissions/d9859f03-c2d3-4adb-a861-026a1dd4eab9

import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5

theorem solution (D1 D2 : Int) :
    4 * ((D1 * D1) * (D2 * (D1 + D2)))
      = (2 * D2 * (D1 + D2)) * (2 * (D1 * D1)) := by
  have h1 : 2 * D2 * (D1 + D2) = 2 * (D2 * (D1 + D2)) := Int.mul_assoc 2 D2 (D1 + D2)
  rw [h1]
  have h2 : (2 * (D2 * (D1 + D2))) * (2 * (D1 * D1))
      = (2 * 2) * ((D2 * (D1 + D2)) * (D1 * D1)) := by
    rw [Int.mul_assoc 2 (D2 * (D1 + D2)) (2 * (D1 * D1)),
        ← Int.mul_assoc (D2 * (D1 + D2)) 2 (D1 * D1),
        Int.mul_comm (D2 * (D1 + D2)) 2,
        Int.mul_assoc 2 (D2 * (D1 + D2)) (D1 * D1),
        ← Int.mul_assoc 2 2 ((D2 * (D1 + D2)) * (D1 * D1))]
  rw [h2, Int.mul_comm (D2 * (D1 + D2)) (D1 * D1)]
  rfl
