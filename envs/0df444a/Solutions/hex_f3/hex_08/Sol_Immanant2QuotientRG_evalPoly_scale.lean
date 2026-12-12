-- Prove2me | solution 1 for Immanant2QuotientRG.evalPoly_scale
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:09:58.27724+00:00
-- url     : https://prove2.me/submissions/7a33c006-f629-4390-a0ca-9093c6d69121

import Definitions.hex_b4.hex_59.Def_Immanant2QuotientRG_92ZVHX

open Immanant2QuotientRG

theorem solution (k : Int) (p : List Int) (x : Int) :
    evalPoly (polyScale k p) x = k * evalPoly p x := by
  induction p with
  | nil => simp [polyScale, evalPoly]
  | cons c cs ih =>
    simp only [polyScale, evalPoly, ih, Int.mul_add]
    have h : x * (k * evalPoly cs x) = k * (x * evalPoly cs x) := by
      rw [← Int.mul_assoc, Int.mul_comm x k, Int.mul_assoc]
    rw [h]
