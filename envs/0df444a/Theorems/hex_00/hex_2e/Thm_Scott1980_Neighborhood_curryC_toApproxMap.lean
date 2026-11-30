-- Prove2me | Theorems.hex_00.hex_2e.Thm_Scott1980_Neighborhood_curryC_toApproxMap
-- name    : Scott1980.Neighborhood.curryC_toApproxMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:02:06.156388+00:00
-- url     : https://prove2.me/theorems/002e9eb8-1863-5209-ae73-475e1d367608
-- title:
--   Neighborhood: curry C to Approx Map
-- statement:
--   `curry(g)` is the curried map of Theorem 3.12.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Table55.lean#L147-L152
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Table55.lean#L147-L152

import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_f3.hex_d3.Def_Scott1980_Neighborhood_Table55
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ : Type*}
  {V : NeighborhoodSystem α} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
  {V₂ : NeighborhoodSystem γ}

theorem Scott1980.Neighborhood.curryC_toApproxMap (φ : (funSpace (prod V₀ V₁) V₂).Element) :
    toApproxMap ((curryC V₀ V₁ V₂).toElementMap φ) = curry (toApproxMap φ) := by sorry
