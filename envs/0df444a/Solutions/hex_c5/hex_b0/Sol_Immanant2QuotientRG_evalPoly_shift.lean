-- Prove2me | solution 1 for Immanant2QuotientRG.evalPoly_shift
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:11:16.314193+00:00
-- url     : https://prove2.me/submissions/b7555ba9-8e20-4bfc-97b6-16b2e13eb68d

import Definitions.hex_b4.hex_59.Def_Immanant2QuotientRG_92ZVHX
import Theorems.hex_e7.hex_54.Thm_Immanant2QuotientRG_evalPoly_comp
import Theorems.hex_07.hex_59.Thm_Immanant2QuotientRG_evalPoly_trim

open Immanant2QuotientRG

theorem solution (p : List Int) (s0 t : Int) :
    evalPoly (polyShift p s0) t = evalPoly p (s0 + t) := by
  unfold polyShift
  rw [evalPoly_trim, evalPoly_comp]
  simp [evalPoly]
