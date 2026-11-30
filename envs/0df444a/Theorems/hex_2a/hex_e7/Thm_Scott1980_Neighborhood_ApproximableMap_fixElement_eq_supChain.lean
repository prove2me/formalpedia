-- Prove2me | Theorems.hex_2a.hex_e7.Thm_Scott1980_Neighborhood_ApproximableMap_fixElement_eq_supChain
-- name    : Scott1980.Neighborhood.ApproximableMap.fixElement_eq_supChain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:49:24.806528+00:00
-- url     : https://prove2.me/theorems/2ae70475-21e7-51e7-8c85-d8b94d69431b
-- title:
--   Approximable Map: fix Element eq sup Chain
-- statement:
--   The approximants `fⁿ(⊥)` form a monotone chain whose sup is `fix(f)`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise408.lean#L66-L73
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise408.lean#L66-L73

import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_32.hex_0a.Def_Scott1980_Neighborhood_Exercise408
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.ApproximableMap

theorem Scott1980.Neighborhood.ApproximableMap.fixElement_eq_supChain (f : ApproximableMap V V) :
    f.fixElement = supChain f.iterElem (iterElem_monotone f) := by sorry
