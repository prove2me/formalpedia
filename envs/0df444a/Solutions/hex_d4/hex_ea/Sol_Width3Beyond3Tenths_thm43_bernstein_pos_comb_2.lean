-- Prove2me | solution 2 for Width3Beyond3Tenths.thm43_bernstein_pos_comb
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:31:58.893369+00:00
-- url     : https://prove2.me/submissions/0220340d-7a4e-4b5a-b987-af23f2971c36

import Definitions.hex_fe.hex_04.Def_Width3Beyond3Tenths_8TNSXG

open Width3Beyond3Tenths

theorem solution
    (c1 c2 w1 w2 : Int) (hc1 : 0 < c1) (hc2 : 0 < c2) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hsum : 0 < w1 + w2) :
    0 < c1 * w1 + c2 * w2 := by
  by_cases h1 : 0 < w1
  · have hp := Int.mul_pos hc1 h1
    have hnn := Int.mul_nonneg (by omega : 0 ≤ c2) hw2
    omega
  · have h2 : 0 < w2 := by omega
    have hp := Int.mul_pos hc2 h2
    have hnn := Int.mul_nonneg (by omega : 0 ≤ c1) hw1
    omega
