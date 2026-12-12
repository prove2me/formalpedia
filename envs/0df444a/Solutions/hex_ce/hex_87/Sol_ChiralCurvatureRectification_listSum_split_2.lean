-- Prove2me | solution 2 for ChiralCurvatureRectification.listSum_split
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T10:01:56.979012+00:00
-- url     : https://prove2.me/submissions/0ad0808f-a22d-47ca-bea4-cced62fd9c9f

import Definitions.hex_ef.hex_57.Def_ChiralCurvatureRectification_8BF9FQ

open ChiralCurvatureRectification ChiralCurvatureRectification.ZOmega ZOmega

theorem solution (L : List Int) :
    listSum L = sumPos L - sumNegMag L := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [listSum, sumPos, sumNegMag]
    split <;> split <;> omega
