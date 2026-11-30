-- Prove2me | Theorems.hex_0d.hex_45.Thm_Scott1980_Neighborhood_Exercise509_iterElem_succ
-- name    : Scott1980.Neighborhood.Exercise509.iterElem_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:11:20.017852+00:00
-- url     : https://prove2.me/theorems/0d454f1c-3ed4-58bb-b38f-9b8cadcc17ab
-- title:
--   Exercise509: iter Elem succ
-- statement:
--   `f.iterElem (n+1) = f(fⁿ(⊥))`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise509.lean#L86-L88
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise509.lean#L86-L88

import Definitions.hex_23.hex_e1.Def_Scott1980_Neighborhood_Exercise407
import Definitions.hex_72.hex_5a.Def_Scott1980_Neighborhood_Exercise509
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.ApproximableMap

theorem Scott1980.Neighborhood.Exercise509.iterElem_succ (f : ApproximableMap V V) (n : ℕ) :
    f.iterElem (n + 1) = f.toElementMap (f.iterElem n) := by sorry

alias «Scott1980».«Neighborhood».«ApproximableMap».«iterElem_succ» := Scott1980.Neighborhood.Exercise509.iterElem_succ
