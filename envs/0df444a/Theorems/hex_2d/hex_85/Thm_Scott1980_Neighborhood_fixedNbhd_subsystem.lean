-- Prove2me | Theorems.hex_2d.hex_85.Thm_Scott1980_Neighborhood_fixedNbhd_subsystem
-- name    : Scott1980.Neighborhood.fixedNbhd_subsystem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:22:29.389623+00:00
-- url     : https://prove2.me/theorems/2d853845-3b2e-55c6-bfb7-7dc29c293239
-- title:
--   Neighborhood: fixed Nbhd subsystem
-- statement:
--   **`fixedNbhd a ◁ E`, unconditionally.** The consistency clause is the same monotonicity +
--   intersectivity calculation as `fixedNbhd`'s own `inter_mem`, just without needing the extra
--   consistency witness `Z`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem85.lean#L79-L86
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem85.lean#L79-L86

import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u
variable {α : Type u} {E : NeighborhoodSystem α}

theorem Scott1980.Neighborhood.fixedNbhd_subsystem (a : ApproximableMap E E) : fixedNbhd a ◁ E := by sorry
