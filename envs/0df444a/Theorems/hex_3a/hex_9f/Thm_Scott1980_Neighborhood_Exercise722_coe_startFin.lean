-- Prove2me | Theorems.hex_3a.hex_9f.Thm_Scott1980_Neighborhood_Exercise722_coe_startFin
-- name    : Scott1980.Neighborhood.Exercise722.coe_startFin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:43:34.883132+00:00
-- url     : https://prove2.me/theorems/3a9f7848-1499-50ae-8f1c-ba50ac6c9f5c
-- title:
--   Exercise722: coe start Fin
-- statement:
--   The Exercise722 construction uses the coe start Fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Equiv.lean#L82-L128
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Equiv.lean#L82-L128

import Definitions.hex_0c.hex_5b.Def_Scott1980_Neighborhood_Exercise722Decide
import Definitions.hex_ae.hex_f5.Def_Scott1980_Neighborhood_Exercise722Equiv
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open scoped Computability
open Sum Set

theorem Scott1980.Neighborhood.Exercise722.coe_startFin : ∀ e : SExpr, (↑(startFin e) : Set (autState e)) = (toNFA e).start
  := by sorry
