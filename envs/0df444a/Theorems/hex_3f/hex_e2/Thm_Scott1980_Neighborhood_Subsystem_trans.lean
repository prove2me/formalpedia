-- Prove2me | Theorems.hex_3f.hex_e2.Thm_Scott1980_Neighborhood_Subsystem_trans
-- name    : Scott1980.Neighborhood.Subsystem.trans
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:57:51.388698+00:00
-- url     : https://prove2.me/theorems/3fe2677a-5ee4-57ab-84f8-2c8b424ff117
-- title:
--   Subsystem: trans
-- statement:
--   The subsystem relation is **transitive**: `D ◁ E` and `E ◁ F` give `D ◁ F`.
--
--   The `inter_closed` clause threads through `E`: from `X, Y ∈ D ⊆ E` and `X ∩ Y ∈ F`, the relation
--   `E ◁ F` puts `X ∩ Y ∈ E`, and then `D ◁ E` puts `X ∩ Y ∈ D`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition610.lean#L71-L75
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition610.lean#L71-L75

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Definitions.hex_7b.hex_48.Def_Scott1980_Neighborhood_Definition610
import Theorems.hex_18.hex_d4.Thm_Scott1980_Neighborhood_Isomorphic_trans

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
variable {α : Type*}
open Scott1980.Neighborhood.Subsystem

theorem Scott1980.Neighborhood.Subsystem.trans {D E F : NeighborhoodSystem α} (h₁ : D ◁ E) (h₂ : E ◁ F) : D ◁ F := by sorry
