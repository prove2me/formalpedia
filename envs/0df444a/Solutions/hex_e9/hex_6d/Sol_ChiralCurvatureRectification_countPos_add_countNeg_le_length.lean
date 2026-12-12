-- Prove2me | solution 1 for ChiralCurvatureRectification.countPos_add_countNeg_le_length
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T09:58:26.115671+00:00
-- url     : https://prove2.me/submissions/7db0c827-ffbc-448b-bf35-7f2af994b892

import Mathlib
import Definitions.hex_ef.hex_57.Def_ChiralCurvatureRectification_8BF9FQ

open ChiralCurvatureRectification ChiralCurvatureRectification.ZOmega ZOmega

theorem solution (L : List Int) :
    countPos L + countNeg L ≤ L.length := by
  induction L with
  | nil => simp [countPos, countNeg]
  | cons x xs ih =>
    simp only [countPos, countNeg, List.length_cons]
    split_ifs <;> omega
