-- Prove2me | Theorems.hex_1e.hex_d8.Thm_Scott1980_Neighborhood_fixedNbhd_sub
-- name    : Scott1980.Neighborhood.fixedNbhd_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:40:10.273131+00:00
-- url     : https://prove2.me/theorems/1ed88824-12dc-5a88-a1fe-48740bfa92dc
-- title:
--   Neighborhood: fixed Nbhd sub
-- statement:
--   `fixedNbhd (sub f) = fixedNbhd f`: `Y (sub f) Y ↔ Y f Y`, since a witness `Y ⊆ Y' ⊆ Y` forces
--   `Y' = Y`. This is the key computation behind `sub`'s idempotency (`sub_sub`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem86.lean#L107-L120
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem86.lean#L107-L120

import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_d3.hex_d2.Def_Scott1980_Neighborhood_Exercise213
import Definitions.hex_fa.hex_3f.Def_Scott1980_Neighborhood_Proposition611
import Definitions.hex_30.hex_7d.Def_Scott1980_Neighborhood_Theorem86
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u
variable {α : Type u} {E : NeighborhoodSystem α}

theorem Scott1980.Neighborhood.fixedNbhd_sub (f : ApproximableMap E E) : fixedNbhd (sub f) = fixedNbhd f := by sorry
