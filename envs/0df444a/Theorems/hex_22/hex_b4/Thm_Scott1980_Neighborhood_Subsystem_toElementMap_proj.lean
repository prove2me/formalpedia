-- Prove2me | Theorems.hex_22.hex_b4.Thm_Scott1980_Neighborhood_Subsystem_toElementMap_proj
-- name    : Scott1980.Neighborhood.Subsystem.toElementMap_proj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:04:56.906829+00:00
-- url     : https://prove2.me/theorems/22b4437a-83ba-5255-b28d-b09e8206b01a
-- title:
--   Subsystem: to Element Map proj
-- statement:
--   **Element-wise description of `j` (Scott's equation).** `j(y) = y ∩ D`: the neighbourhoods of
--   `j(y)` are exactly the `D`-neighbourhoods that already belong to `y`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition612.lean#L107-L113
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition612.lean#L107-L113

import Definitions.hex_7b.hex_48.Def_Scott1980_Neighborhood_Definition610
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_82.hex_d6.Def_Scott1980_Neighborhood_Proposition612
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*}
open Scott1980.Neighborhood.Subsystem
variable {D E : NeighborhoodSystem α}

theorem Scott1980.Neighborhood.Subsystem.toElementMap_proj (h : D ◁ E) (y : E.Element) {X : Set α} :
    (h.proj.toElementMap y).mem X ↔ y.mem X ∧ D.mem X := by sorry
