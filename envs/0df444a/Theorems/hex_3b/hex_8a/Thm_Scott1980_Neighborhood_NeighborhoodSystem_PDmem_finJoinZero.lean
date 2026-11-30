-- Prove2me | Theorems.hex_3b.hex_8a.Thm_Scott1980_Neighborhood_NeighborhoodSystem_PDmem_finJoinZero
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.PDmem_finJoinZero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:42:06.308258+00:00
-- url     : https://prove2.me/theorems/3b8aa9ad-bc69-5397-86b0-d70d4a1758d7
-- title:
--   Neighborhood System: PDmem fin Join Zero
-- statement:
--   The Neighborhood System construction uses the PDmem fin Join Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition711.lean#L86-L88
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition711.lean#L86-L88

import Definitions.hex_d8.hex_05.Def_Scott1980_Neighborhood_Proposition710
import Mathlib.Tactic
import Definitions.hex_c2.hex_16.Def_Scott1980_Neighborhood_Definition711
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.NeighborhoodSystem.PDmem_finJoinZero {W : Set (Set α)} :
    (V.PDfinJoinZero).mem W ↔ W = V.PowerDomain.master := by sorry
