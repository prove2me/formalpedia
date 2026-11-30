-- Prove2me | Theorems.hex_2e.hex_a8.Thm_Scott1980_Neighborhood_Subsystem_refl
-- name    : Scott1980.Neighborhood.Subsystem.refl
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:42:45.088052+00:00
-- url     : https://prove2.me/theorems/2ea81c52-8953-52b1-bdbe-b6739989761e
-- title:
--   Subsystem: refl
-- statement:
--   The subsystem relation is **reflexive**: `D ◁ D`. (The `inter_closed` clause is trivial — the
--   hypothesis is already the conclusion.)
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition610.lean#L62-L65
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition610.lean#L62-L65

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Definitions.hex_7b.hex_48.Def_Scott1980_Neighborhood_Definition610
import Theorems.hex_dd.hex_15.Thm_Scott1980_Neighborhood_Isomorphic_refl

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
variable {α : Type*}
open Scott1980.Neighborhood.Subsystem

theorem Scott1980.Neighborhood.Subsystem.refl (D : NeighborhoodSystem α) : D ◁ D := by sorry
