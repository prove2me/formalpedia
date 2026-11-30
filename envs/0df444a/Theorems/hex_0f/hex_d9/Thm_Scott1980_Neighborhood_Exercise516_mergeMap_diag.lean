-- Prove2me | Theorems.hex_0f.hex_d9.Thm_Scott1980_Neighborhood_Exercise516_mergeMap_diag
-- name    : Scott1980.Neighborhood.Exercise516.mergeMap_diag
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:45:26.718787+00:00
-- url     : https://prove2.me/theorems/0fd9ab48-e5a6-50c2-ad29-0d9112964d97
-- title:
--   Exercise516: merge Map diag
-- statement:
--   **Exercise 5.16 (Scott 1981, PRG-19).** `merge(x, x) = d(x)` for all `x ∈ |C|` (the doubling map
--   of Example 4.4).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516.lean#L502-L516
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516.lean#L502-L516

import Definitions.hex_31.hex_25.Def_Scott1980_Neighborhood_Exercise419
import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_7e.hex_00.Def_Scott1980_Neighborhood_Exercise516
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44 Exercise419
variable {β : Type*}

theorem Scott1980.Neighborhood.Exercise516.mergeMap_diag (x : C.Element) :
    mergeMap.toElementMap (pair x x) = dMap.toElementMap x := by sorry
