-- Prove2me | solution 1 for OpenAISunflowersSharpExt.sumShiftSq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:06:54.484761+00:00
-- url     : https://prove2.me/submissions/69a84cec-5679-43c7-bf48-842579f7a089

import Definitions.hex_7e.hex_f3.Def_OpenAISunflowersSharpExt_92PT7F
import Theorems.hex_91.hex_9e.Thm_OpenAISunflowersSharpExt_sq_nonneg_int

open OpenAISunflowersSharpExt

theorem solution (v1 : Int) (vs : List Int) : 0 ≤ sumShiftSqInt v1 vs := by
  induction vs with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    change 0 ≤ (x - v1) * (x - v1) + sumShiftSqInt v1 xs
    exact Int.add_nonneg (sq_nonneg_int (x - v1)) ih
