-- Prove2me | solution 1 for ChiralCurvatureRectification.listSum_split
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T10:01:27.146804+00:00
-- url     : https://prove2.me/submissions/f620b6c5-7391-403a-ac0a-e5595c6f5651

import Mathlib
import Definitions.hex_ef.hex_57.Def_ChiralCurvatureRectification_8BF9FQ

open ChiralCurvatureRectification ChiralCurvatureRectification.ZOmega ZOmega

theorem solution (L : List Int) :
    listSum L = sumPos L - sumNegMag L := by
  induction L with
  | nil => simp [listSum, sumPos, sumNegMag]
  | cons y ys ih =>
    simp only [listSum, sumPos, sumNegMag]
    split_ifs <;> omega
