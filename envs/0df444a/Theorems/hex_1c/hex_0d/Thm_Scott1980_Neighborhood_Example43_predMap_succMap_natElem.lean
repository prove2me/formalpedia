-- Prove2me | Theorems.hex_1c.hex_0d.Thm_Scott1980_Neighborhood_Example43_predMap_succMap_natElem
-- name    : Scott1980.Neighborhood.Example43.predMap_succMap_natElem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:47:58.418897+00:00
-- url     : https://prove2.me/theorems/1c0dfdb3-d498-4e33-8397-0610e51559b4
-- title:
--   Example43: pred Map succ Map nat Elem
-- statement:
--   `pred(succ(n̂)) = n̂`: the predecessor undoes the successor on total elements. (A sample of the
--   "recursion" reasoning Scott highlights; cf. the iterated-summation example.)
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example43.lean#L268-L270
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example43.lean#L268-L270

import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_f0.hex_1a.Def_Scott1980_Neighborhood_Example43
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example43
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.Example43.predMap_succMap_natElem (n : ℕ) :
    predMap.toElementMap (succMap.toElementMap (natElem n)) = natElem n := by sorry
