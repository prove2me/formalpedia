-- Prove2me | Theorems.hex_32.hex_b4.Thm_Scott1980_Neighborhood_Exercise509_iterElem_le_fixElement
-- name    : Scott1980.Neighborhood.Exercise509.iterElem_le_fixElement
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:03:04.164401+00:00
-- url     : https://prove2.me/theorems/32b4671e-2176-5dbb-98de-da61006c1581
-- title:
--   Exercise509: iter Elem le fix Element
-- statement:
--   `fⁿ(⊥) ⊑ fix(f)`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise509.lean#L146-L149
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise509.lean#L146-L149

import Definitions.hex_23.hex_e1.Def_Scott1980_Neighborhood_Exercise407
import Definitions.hex_72.hex_5a.Def_Scott1980_Neighborhood_Exercise509
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.ApproximableMap

theorem Scott1980.Neighborhood.Exercise509.iterElem_le_fixElement (f : ApproximableMap V V) (n : ℕ) :
    f.iterElem n ≤ f.fixElement := by sorry

alias «Scott1980».«Neighborhood».«ApproximableMap».«iterElem_le_fixElement» := Scott1980.Neighborhood.Exercise509.iterElem_le_fixElement
