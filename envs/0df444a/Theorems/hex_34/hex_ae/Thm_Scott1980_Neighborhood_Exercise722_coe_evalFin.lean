-- Prove2me | Theorems.hex_34.hex_ae.Thm_Scott1980_Neighborhood_Exercise722_coe_evalFin
-- name    : Scott1980.Neighborhood.Exercise722.coe_evalFin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:43:49.90516+00:00
-- url     : https://prove2.me/theorems/34ae52e4-6b3f-5989-b67c-ff1e5ec68a87
-- title:
--   Exercise722: coe eval Fin
-- statement:
--   The Exercise722 construction uses the coe eval Fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Equiv.lean#L241-L245
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Equiv.lean#L241-L245

import Definitions.hex_0c.hex_5b.Def_Scott1980_Neighborhood_Exercise722Decide
import Definitions.hex_ae.hex_f5.Def_Scott1980_Neighborhood_Exercise722Equiv
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open scoped Computability
open Sum Set

theorem Scott1980.Neighborhood.Exercise722.coe_evalFin (e : SExpr) (w : List Bool) :
    (↑(evalFin e w) : Set (autState e)) = (toNFA e).eval w := by sorry
