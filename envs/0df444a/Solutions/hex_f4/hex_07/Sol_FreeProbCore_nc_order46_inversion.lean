-- Prove2me | solution 1 for FreeProbCore.nc_order46_inversion
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T21:57:15.285064+00:00
-- url     : https://prove2.me/submissions/7b95029a-1197-4618-866b-ebc80af007a2

import Definitions.hex_84.hex_79.Def_FreeProbCore_8B4TNQ

open FreeProbCore

theorem solution (k2 k4 k6 : Int) :
    let m2 := k2
    let m4 := k4 + 2 * (k2 * k2)
    let m6 := k6 + 6 * (k4 * k2) + 5 * (k2 * k2 * k2)
    (m4 - 2 * (m2 * m2) = k4) ∧
    (m6 - 6 * (m4 * m2) + 7 * (m2 * m2 * m2) = k6) := by
  dsimp only
  refine ⟨by omega, ?_⟩
  have h1 : (k4 + 2 * (k2 * k2)) * k2 = k4 * k2 + 2 * (k2 * k2 * k2) := by
    rw [Int.add_mul, Int.mul_assoc 2 (k2 * k2) k2]
  rw [h1, Int.mul_add]
  omega
