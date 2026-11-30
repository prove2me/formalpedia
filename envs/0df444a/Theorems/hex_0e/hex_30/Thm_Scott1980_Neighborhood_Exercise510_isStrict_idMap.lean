-- Prove2me | Theorems.hex_0e.hex_30.Thm_Scott1980_Neighborhood_Exercise510_isStrict_idMap
-- name    : Scott1980.Neighborhood.Exercise510.isStrict_idMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:43:49.616826+00:00
-- url     : https://prove2.me/theorems/0e3021bf-5cbb-50a5-b3a0-9c25c7db187a
-- title:
--   Exercise510: is Strict id Map
-- statement:
--   The identity is strict.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise510.lean#L308-L310
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise510.lean#L308-L310

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_76.hex_4f.Def_Scott1980_Neighborhood_Exercise510
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise510
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
variable {α β γ : Type*}
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.Exercise510.isStrict_idMap : IsStrict (idMap V₀) := by sorry
