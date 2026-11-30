-- Prove2me | Theorems.hex_1f.hex_fe.Thm_Scott1980_Neighborhood_NeighborhoodSystem_PDmem_singleton
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.PDmem_singleton
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:42:06.237068+00:00
-- url     : https://prove2.me/theorems/1ffebf27-30f8-5202-b16c-0062057d5bb2
-- title:
--   Neighborhood System: PDmem singleton
-- statement:
--   The Neighborhood System construction uses the PDmem singleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition711.lean#L117-L125
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition711.lean#L117-L125

import Definitions.hex_d8.hex_05.Def_Scott1980_Neighborhood_Proposition710
import Mathlib.Tactic
import Definitions.hex_c2.hex_16.Def_Scott1980_Neighborhood_Definition711
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.NeighborhoodSystem.PDmem_singleton {x : V.Element} {W : Set (Set α)} :
    (V.PDsingleton x).mem W ↔
      ∃ X, x.mem X ∧ V.PowerDomain.mem W ∧ V.upSet X ⊆ W := by sorry
