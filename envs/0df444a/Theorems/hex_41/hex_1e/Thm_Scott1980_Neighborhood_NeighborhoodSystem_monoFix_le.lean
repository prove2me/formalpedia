-- Prove2me | Theorems.hex_41.hex_1e.Thm_Scott1980_Neighborhood_NeighborhoodSystem_monoFix_le
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.monoFix_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:56:32.384768+00:00
-- url     : https://prove2.me/theorems/411e7b25-23b5-42d8-be14-d83d329e6355
-- title:
--   Neighborhood System: mono Fix le
-- statement:
--   `monoFix f ha ⊑ a`: the least fixed point lies below the given pre-fixed point `a`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise413.lean#L73-L74
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise413.lean#L73-L74

import Definitions.hex_64.hex_f6.Def_Scott1980_Neighborhood_Exercise118
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_b9.hex_89.Def_Scott1980_Neighborhood_Exercise413
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.NeighborhoodSystem

theorem Scott1980.Neighborhood.NeighborhoodSystem.monoFix_le (f : V.Element → V.Element) {a : V.Element} (ha : f a ≤ a) :
    monoFix f ha ≤ a := by sorry
