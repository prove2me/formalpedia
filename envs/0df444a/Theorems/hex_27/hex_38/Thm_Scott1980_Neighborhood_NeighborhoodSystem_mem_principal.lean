-- Prove2me | Theorems.hex_27.hex_38.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_principal
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.mem_principal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:10:41.454101+00:00
-- url     : https://prove2.me/theorems/2738d34b-4d3b-5719-b7f0-2e4ac1fa876b
-- title:
--   Neighborhood System: mem principal
-- statement:
--   The Neighborhood System construction uses the mem principal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Basic.lean#L358-L359
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Basic.lean#L358-L359

import Mathlib.Data.Set.Basic
import Mathlib.Order.Hom.Basic
import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.NeighborhoodSystem.mem_principal {X Y : Set α} (hX : V.mem X) :
    (V.principal hX).mem Y ↔ V.mem Y ∧ X ⊆ Y := by sorry
