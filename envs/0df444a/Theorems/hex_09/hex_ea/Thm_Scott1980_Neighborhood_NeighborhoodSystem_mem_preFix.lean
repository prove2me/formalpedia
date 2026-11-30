-- Prove2me | Theorems.hex_09.hex_ea.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_preFix
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.mem_preFix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:09:35.476195+00:00
-- url     : https://prove2.me/theorems/09eaa94e-2b2b-5956-908a-3bf3528bf195
-- title:
--   Neighborhood System: mem pre Fix
-- statement:
--   The Neighborhood System construction uses the mem pre Fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise413.lean#L58-L59
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise413.lean#L58-L59

import Definitions.hex_64.hex_f6.Def_Scott1980_Neighborhood_Exercise118
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_b9.hex_89.Def_Scott1980_Neighborhood_Exercise413
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.NeighborhoodSystem

theorem Scott1980.Neighborhood.NeighborhoodSystem.mem_preFix {f : V.Element → V.Element} {x : V.Element} :
    x ∈ preFix f ↔ f x ≤ x := by sorry
