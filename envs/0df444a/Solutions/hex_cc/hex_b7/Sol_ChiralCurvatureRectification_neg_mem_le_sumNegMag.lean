-- Prove2me | solution 1 for ChiralCurvatureRectification.neg_mem_le_sumNegMag
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T09:59:00.292731+00:00
-- url     : https://prove2.me/submissions/01acd819-c848-465d-b1d5-38b76c81241f

import Mathlib
import Definitions.hex_ef.hex_57.Def_ChiralCurvatureRectification_8BF9FQ

open ChiralCurvatureRectification ChiralCurvatureRectification.ZOmega ZOmega

theorem solution (L : List Int) (x : Int) (hx : x ∈ L) :
    -x ≤ sumNegMag L := by
  have h0 : ∀ L : List Int, 0 ≤ sumNegMag L := by
    intro L; induction L with
    | nil => simp [sumNegMag]
    | cons y ys ih => simp only [sumNegMag]; split_ifs <;> omega
  induction L with
  | nil => simp at hx
  | cons y ys ih =>
    have := h0 ys
    simp only [sumNegMag]
    rcases List.mem_cons.mp hx with rfl | h
    · split_ifs <;> omega
    · have := ih h; split_ifs <;> omega
