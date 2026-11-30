-- Prove2me | Theorems.hex_0e.hex_7e.Thm_Scott1980_Neighborhood_Example43_succMap_natElem
-- name    : Scott1980.Neighborhood.Example43.succMap_natElem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:01:29.866763+00:00
-- url     : https://prove2.me/theorems/0e7e123c-bad0-5ec1-b98a-79356f4c731e
-- title:
--   Example43: succ Map nat Elem
-- statement:
--   `succ(n̂) = (n+1)^`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example43.lean#L210-L211
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example43.lean#L210-L211

import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_f0.hex_1a.Def_Scott1980_Neighborhood_Example43
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example43
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.Example43.succMap_natElem (n : ℕ) : succMap.toElementMap (natElem n) = natElem (n + 1) := by sorry
