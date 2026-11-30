-- Prove2me | Theorems.hex_08.hex_28.Thm_Scott1980_Neighborhood_ApproximableMap_mem_supChain
-- name    : Scott1980.Neighborhood.ApproximableMap.mem_supChain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:48:12.659339+00:00
-- url     : https://prove2.me/theorems/082893e8-017a-5c64-a646-0a10f6fbd2ce
-- title:
--   Approximable Map: mem sup Chain
-- statement:
--   The Approximable Map construction uses the mem sup Chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise408.lean#L47-L49
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise408.lean#L47-L49

import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_32.hex_0a.Def_Scott1980_Neighborhood_Exercise408
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.ApproximableMap

theorem Scott1980.Neighborhood.ApproximableMap.mem_supChain (s : ℕ → V.Element) (hmono : Monotone s) {Z : Set α} :
    (supChain s hmono).mem Z ↔ ∃ n, (s n).mem Z := by sorry
