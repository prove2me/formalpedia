-- Prove2me | solution 2 for ChiralCurvatureRectification.neg_mem_le_sumNegMag
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T10:06:11.593658+00:00
-- url     : https://prove2.me/submissions/a4d6b62a-3a5a-43d4-baed-7c4ce4d55f35

import Definitions.hex_ef.hex_57.Def_ChiralCurvatureRectification_8BF9FQ

open ChiralCurvatureRectification ChiralCurvatureRectification.ZOmega ZOmega

theorem solution (L : List Int) (x : Int) (hx : x ∈ L) :
    -x ≤ sumNegMag L := by
  induction L with
  | nil => cases hx
  | cons y ys ih =>
    have hneg_ys : sumNegMag ys ≥ 0 := by
      clear hx ih x y
      induction ys with
      | nil => simp [sumNegMag]
      | cons z zs ihz =>
        simp only [sumNegMag]
        split <;> omega
    simp only [sumNegMag]
    cases hx with
    | head =>
      split <;> omega
    | tail _ hmem =>
      have := ih hmem
      split <;> omega
