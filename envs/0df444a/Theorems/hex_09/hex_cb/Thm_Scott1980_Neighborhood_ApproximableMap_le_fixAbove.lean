-- Prove2me | Theorems.hex_09.hex_cb.Thm_Scott1980_Neighborhood_ApproximableMap_le_fixAbove
-- name    : Scott1980.Neighborhood.ApproximableMap.le_fixAbove
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:46:37.967842+00:00
-- url     : https://prove2.me/theorems/09cb46e1-859e-5338-971b-575b366a468d
-- title:
--   Approximable Map: le fix Above
-- statement:
--   `a ⊑ fixAbove f ha`: the constructed fixed point lies above `a` (it is the `n = 0` term).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise407.lean#L71-L76
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise407.lean#L71-L76

import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_23.hex_e1.Def_Scott1980_Neighborhood_Exercise407
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.ApproximableMap

theorem Scott1980.Neighborhood.ApproximableMap.le_fixAbove (f : ApproximableMap V V) {a : V.Element} (ha : a ≤ f.toElementMap a) :
    a ≤ f.fixAbove ha := by sorry
