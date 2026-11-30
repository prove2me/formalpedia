-- Prove2me | Theorems.hex_15.hex_2c.Thm_Scott1980_Neighborhood_Exercise722_subsetB_iff
-- name    : Scott1980.Neighborhood.Exercise722.subsetB_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:44:35.936992+00:00
-- url     : https://prove2.me/theorems/152ccf72-9644-4fbe-b085-30d6d55ebce2
-- title:
--   Exercise722: subset B iff
-- statement:
--   The Exercise722 construction uses the subset B iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Equiv.lean#L334-L356
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Equiv.lean#L334-L356

import Definitions.hex_0c.hex_5b.Def_Scott1980_Neighborhood_Exercise722Decide
import Definitions.hex_ae.hex_f5.Def_Scott1980_Neighborhood_Exercise722Equiv
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open scoped Computability
open Sum Set

theorem Scott1980.Neighborhood.Exercise722.subsetB_iff (e1 e2 : SExpr) : subsetB e1 e2 = true ↔ denote e1 ⊆ denote e2 := by sorry
