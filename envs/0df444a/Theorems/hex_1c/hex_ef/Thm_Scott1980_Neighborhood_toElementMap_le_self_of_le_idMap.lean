-- Prove2me | Theorems.hex_1c.hex_ef.Thm_Scott1980_Neighborhood_toElementMap_le_self_of_le_idMap
-- name    : Scott1980.Neighborhood.toElementMap_le_self_of_le_idMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:29:54.978653+00:00
-- url     : https://prove2.me/theorems/1cefaeb7-e937-5a25-9de7-7411d8985628
-- title:
--   Neighborhood: to Element Map le self of le id Map
-- statement:
--   `a ≤ idMap E` unwound at the element level: `a(x) ≤ x` for every `x`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition810.lean#L84-L87
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition810.lean#L84-L87

import Definitions.hex_0e.hex_dc.Def_Scott1980_Neighborhood_Definition89
import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_34.hex_44.Def_Scott1980_Neighborhood_Theorem69
import Definitions.hex_e2.hex_cf.Def_Scott1980_Neighborhood_Proposition810
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Exercise326
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.toElementMap_le_self_of_le_idMap {a : ApproximableMap E E} (ha : a ≤ idMap E)
    (x : E.Element) : a.toElementMap x ≤ x := by sorry
