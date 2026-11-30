-- Prove2me | Theorems.hex_33.hex_23.Thm_Scott1980_Neighborhood_ApproximableMap_iterElem_zero
-- name    : Scott1980.Neighborhood.ApproximableMap.iterElem_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:56:14.908306+00:00
-- url     : https://prove2.me/theorems/3323e274-51ea-54df-b043-07bea422cc68
-- title:
--   Approximable Map: iter Elem zero
-- statement:
--   The Approximable Map construction uses the iter Elem zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise408.lean#L58-L59
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise408.lean#L58-L59

import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_32.hex_0a.Def_Scott1980_Neighborhood_Exercise408
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.ApproximableMap

theorem Scott1980.Neighborhood.ApproximableMap.iterElem_zero (f : ApproximableMap V V) : f.iterElem 0 = V.bot := by sorry
