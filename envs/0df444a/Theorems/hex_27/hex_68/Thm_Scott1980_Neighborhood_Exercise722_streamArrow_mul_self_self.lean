-- Prove2me | Theorems.hex_27.hex_68.Thm_Scott1980_Neighborhood_Exercise722_streamArrow_mul_self_self
-- name    : Scott1980.Neighborhood.Exercise722.streamArrow_mul_self_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:35:51.234378+00:00
-- url     : https://prove2.me/theorems/27689412-a82f-52e1-8ca2-354987c4a85d
-- title:
--   Exercise722: stream Arrow mul self self
-- statement:
--   **Scott's second equation.** `σ⃗·σ⃗·σ⃗ = σ⃗`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722.lean#L400-L402
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722.lean#L400-L402

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Mathlib.Data.Set.Insert
import Definitions.hex_b3.hex_ca.Def_Scott1980_Neighborhood_Exercise722
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.Exercise722.streamArrow_mul_self_self (σ : List Bool) :
    mulElem (mulElem (streamArrow σ) (streamArrow σ)) (streamArrow σ) = streamArrow σ := by sorry
