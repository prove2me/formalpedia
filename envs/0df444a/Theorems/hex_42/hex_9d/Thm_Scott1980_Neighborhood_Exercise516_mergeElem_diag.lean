-- Prove2me | Theorems.hex_42.hex_9d.Thm_Scott1980_Neighborhood_Exercise516_mergeElem_diag
-- name    : Scott1980.Neighborhood.Exercise516.mergeElem_diag
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:08:10.688208+00:00
-- url     : https://prove2.me/theorems/429d873d-953b-5d4a-85d2-027e86238b03
-- title:
--   Exercise516: merge Elem diag
-- statement:
--   On the diagonal `merge(⟨(s, σ), (s, σ)⟩)` doubles `σ`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516.lean#L370-L371
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516.lean#L370-L371

import Definitions.hex_31.hex_25.Def_Scott1980_Neighborhood_Exercise419
import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_7e.hex_00.Def_Scott1980_Neighborhood_Exercise516
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44 Exercise419
variable {β : Type*}

theorem Scott1980.Neighborhood.Exercise516.mergeElem_diag (s : Bool) (σ : Str) : mergeElem σ s σ s = shapeElem s (double σ) := by sorry
