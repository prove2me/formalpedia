-- Prove2me | Theorems.hex_3a.hex_38.Thm_Scott1980_Neighborhood_ApproximableMap_iterMap_succ
-- name    : Scott1980.Neighborhood.ApproximableMap.iterMap_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:43:08.806875+00:00
-- url     : https://prove2.me/theorems/3a389155-08d1-5d1d-816e-e67b7e13bcd4
-- title:
--   Approximable Map: iter Map succ
-- statement:
--   The Approximable Map construction uses the iter Map succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem41.lean#L58-L59
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem41.lean#L58-L59

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.ApproximableMap

theorem Scott1980.Neighborhood.ApproximableMap.iterMap_succ (f : ApproximableMap V V) (n : ℕ) :
    f.iterMap (n + 1) = f.comp (f.iterMap n) := by sorry

attribute [defeq] Scott1980.Neighborhood.ApproximableMap.iterMap_succ
