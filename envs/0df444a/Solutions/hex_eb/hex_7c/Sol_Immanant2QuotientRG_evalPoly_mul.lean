-- Prove2me | solution 1 for Immanant2QuotientRG.evalPoly_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:10:26.572588+00:00
-- url     : https://prove2.me/submissions/6d2f8426-a025-4ab2-84f4-5287383973ae

import Definitions.hex_b4.hex_59.Def_Immanant2QuotientRG_92ZVHX
import Theorems.hex_fd.hex_bb.Thm_Immanant2QuotientRG_evalPoly_add
import Theorems.hex_f3.hex_08.Thm_Immanant2QuotientRG_evalPoly_scale

open Immanant2QuotientRG

theorem solution (p q : List Int) (x : Int) :
    evalPoly (polyMul p q) x = evalPoly p x * evalPoly q x := by
  induction p with
  | nil => simp [polyMul, evalPoly]
  | cons a as ih =>
    simp only [polyMul, evalPoly_add, evalPoly_scale, evalPoly, ih, Int.add_mul]
    have h : x * (evalPoly as x * evalPoly q x) = x * evalPoly as x * evalPoly q x :=
      (Int.mul_assoc x (evalPoly as x) (evalPoly q x)).symm
    omega
