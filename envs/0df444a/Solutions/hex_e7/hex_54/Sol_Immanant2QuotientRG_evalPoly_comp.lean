-- Prove2me | solution 1 for Immanant2QuotientRG.evalPoly_comp
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:10:43.187074+00:00
-- url     : https://prove2.me/submissions/196d3930-3276-4a28-a0ec-7cb924de60a5

import Definitions.hex_b4.hex_59.Def_Immanant2QuotientRG_92ZVHX
import Theorems.hex_fd.hex_bb.Thm_Immanant2QuotientRG_evalPoly_add
import Theorems.hex_eb.hex_7c.Thm_Immanant2QuotientRG_evalPoly_mul

open Immanant2QuotientRG

theorem solution (p q : List Int) (x : Int) :
    evalPoly (polyComp p q) x = evalPoly p (evalPoly q x) := by
  induction p with
  | nil => simp [polyComp, evalPoly]
  | cons c cs ih =>
    simp only [polyComp, evalPoly_add, evalPoly_mul, evalPoly, ih]
    omega
