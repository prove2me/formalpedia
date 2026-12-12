-- Prove2me | solution 1 for ChiralCurvatureRectification.mem_le_sumPos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T09:59:34.747375+00:00
-- url     : https://prove2.me/submissions/c2669ce2-292b-47ff-9d65-90498312e449

import Mathlib
import Definitions.hex_ef.hex_57.Def_ChiralCurvatureRectification_8BF9FQ

open ChiralCurvatureRectification ChiralCurvatureRectification.ZOmega ZOmega

theorem solution (L : List Int) (x : Int) (hx : x ∈ L) :
    x ≤ sumPos L := by
  have h0 : ∀ L : List Int, 0 ≤ sumPos L := by
    intro L; induction L with
    | nil => simp [sumPos]
    | cons y ys ih => simp only [sumPos]; split_ifs <;> omega
  induction L with
  | nil => simp at hx
  | cons y ys ih =>
    have := h0 ys
    simp only [sumPos]
    rcases List.mem_cons.mp hx with rfl | h
    · split_ifs <;> omega
    · have := ih h; split_ifs <;> omega
