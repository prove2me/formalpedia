-- Prove2me | solution 1 for Width3Beyond3Tenths.thm43_bernstein_pos_comb
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:27:27.765804+00:00
-- url     : https://prove2.me/submissions/31157028-f36f-4f4b-b5ea-640d4a72d5c4

import Definitions.hex_fe.hex_04.Def_Width3Beyond3Tenths_8TNSXG
import Mathlib.Tactic

open Width3Beyond3Tenths
theorem solution (c1 c2 w1 w2 : Int) (hc1 : 0 < c1) (hc2 : 0 < c2) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hsum : 0 < w1 + w2) :
    0 < c1 * w1 + c2 * w2 := by
  rcases hw1.eq_or_lt with h | h
  · subst h; have : 0 < w2 := by linarith
    nlinarith [mul_pos hc2 this]
  · nlinarith [mul_pos hc1 h, mul_nonneg hc2.le hw2]
