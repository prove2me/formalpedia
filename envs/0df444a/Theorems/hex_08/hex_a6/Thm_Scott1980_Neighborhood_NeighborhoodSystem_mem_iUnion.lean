-- Prove2me | Theorems.hex_08.hex_a6.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_iUnion
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.mem_iUnion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:16:39.771157+00:00
-- url     : https://prove2.me/theorems/08a6d9d5-7881-4b99-bac6-c132d247c721
-- title:
--   Neighborhood System: mem i Union
-- statement:
--   The Neighborhood System construction uses the mem i Union property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem111.lean#L79-L80
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem111.lean#L79-L80

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Order.Monotone.Basic
import Definitions.hex_79.hex_e7.Def_Scott1980_Neighborhood_Theorem111
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.NeighborhoodSystem.mem_iUnion (x : ℕ → V.Element) (hmono : Monotone x) {X : Set α} :
    (V.iUnion x hmono).mem X ↔ ∃ n, (x n).mem X := by sorry
