-- Prove2me | solution 1 for Immanant2QuotientRG.evalPoly_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:10:15.136326+00:00
-- url     : https://prove2.me/submissions/e2cf9af4-1312-4b44-94c7-bb58d8f8d5b9

import Definitions.hex_b4.hex_59.Def_Immanant2QuotientRG_92ZVHX

open Immanant2QuotientRG

theorem solution (p q : List Int) (x : Int) :
    evalPoly (polyAdd p q) x = evalPoly p x + evalPoly q x := by
  induction p generalizing q with
  | nil => simp [polyAdd, evalPoly]
  | cons a as ih =>
    cases q with
    | nil => simp [polyAdd, evalPoly]
    | cons b bs =>
      simp only [polyAdd, evalPoly, ih, Int.mul_add]
      omega
