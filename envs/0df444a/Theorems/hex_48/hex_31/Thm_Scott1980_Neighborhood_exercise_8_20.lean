-- Prove2me | Theorems.hex_48.hex_31.Thm_Scott1980_Neighborhood_exercise_8_20
-- name    : Scott1980.Neighborhood.exercise_8_20
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:09:07.771114+00:00
-- url     : https://prove2.me/theorems/4831bf46-62ff-509c-b144-6174140e3476
-- title:
--   Neighborhood: exercise 8 20
-- statement:
--   **Exercise 8.20.** For any domain `D`, `D ⊴ D×D` and `D ⊴ D→D` (unconditionally — no hypotheses
--   needed, unlike Exercise 8.19). See the module docstring for the discussion of computability and
--   multiplicity of projection pairs that Scott also asks about.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise820.lean#L207-L208
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise820.lean#L207-L208

import Definitions.hex_db.hex_fe.Def_Scott1980_Neighborhood_Exercise817
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_6f.hex_07.Def_Scott1980_Neighborhood_Exercise820
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u v
variable {α : Type u} (D : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.exercise_8_20 : D ⊴ prod D D ∧ D ⊴ funSpace D D := by sorry
