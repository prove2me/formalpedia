-- Prove2me | solution 2 for ChiralCurvatureRectification.countPos_add_countNeg_le_length
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T10:13:40.495271+00:00
-- url     : https://prove2.me/submissions/9a7fe7f5-1aae-4396-9a00-371ab31c44c7

import Definitions.hex_ef.hex_57.Def_ChiralCurvatureRectification_8BF9FQ

open ChiralCurvatureRectification ChiralCurvatureRectification.ZOmega ZOmega

theorem solution (L : List Int) :
    countPos L + countNeg L ≤ L.length := by
  induction L with
  | nil => simp [countPos, countNeg]
  | cons x xs ih =>
    simp only [countPos, countNeg, List.length_cons]
    split <;> split <;> omega
