-- Prove2me | solution 1 for ExactSignedHermitianBrouwer.young_fourth_power_nat
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:06:01.750076+00:00
-- url     : https://prove2.me/submissions/a1b381f3-f32b-4012-851f-69d057c02c2a

import Theorems.hex_db.hex_c3.Thm_ExactSignedHermitianBrouwer_young_fourth_power_int

open ExactSignedHermitianBrouwer

theorem solution (A B : Nat) :
    4 * (A * A * A) * B <= 3 * (A * A * A * A) + B * B * B * B := by
  have h := young_fourth_power_int (A : Int) (B : Int)
  exact Int.ofNat_le.mp (by simpa [Int.natCast_mul, Int.natCast_add] using h)
