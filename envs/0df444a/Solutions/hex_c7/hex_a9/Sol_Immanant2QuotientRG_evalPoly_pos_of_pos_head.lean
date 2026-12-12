-- Prove2me | solution 1 for Immanant2QuotientRG.evalPoly_pos_of_pos_head
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:12:17.602952+00:00
-- url     : https://prove2.me/submissions/218fe5c1-9e66-4ace-b393-8da4c8e1c5ae

import Definitions.hex_b4.hex_59.Def_Immanant2QuotientRG_92ZVHX
import Theorems.hex_59.hex_49.Thm_Immanant2QuotientRG_evalPoly_nonneg_of_allNonneg

open Immanant2QuotientRG

theorem solution (c : Int) (cs : List Int) (hc : 0 < c)
    (hcs : allNonneg cs = true) (t : Nat) :
    0 < evalPoly (c :: cs) (t : Int) := by
  simp only [evalPoly]
  have h1 := evalPoly_nonneg_of_allNonneg cs hcs t
  have h2 : 0 ≤ (t : Int) * evalPoly cs (t : Int) :=
    Int.mul_nonneg (Int.natCast_nonneg t) h1
  exact Int.add_pos_of_pos_of_nonneg hc h2
