-- Prove2me | solution 2 for ChiralCurvatureRectification.mem_le_sumPos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T10:04:25.92551+00:00
-- url     : https://prove2.me/submissions/13406d68-31b9-4f75-9c3c-d69acae13e06

import Definitions.hex_ef.hex_57.Def_ChiralCurvatureRectification_8BF9FQ

open ChiralCurvatureRectification ChiralCurvatureRectification.ZOmega ZOmega

theorem solution (L : List Int) (x : Int) (hx : x ∈ L) :
    x ≤ sumPos L := by
  induction L with
  | nil => cases hx
  | cons y ys ih =>
    have hpos_ys : sumPos ys ≥ 0 := by
      clear hx ih x y
      induction ys with
      | nil => simp [sumPos]
      | cons z zs ihz =>
        simp only [sumPos]
        split <;> omega
    simp only [sumPos]
    cases hx with
    | head =>
      split <;> omega
    | tail _ hmem =>
      have := ih hmem
      split <;> omega
