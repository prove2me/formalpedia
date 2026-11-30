-- Prove2me | Theorems.hex_14.hex_46.Thm_Scott1980_Neighborhood_funSpace_self_isomorphic
-- name    : Scott1980.Neighborhood.funSpace_self_isomorphic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:54:43.388852+00:00
-- url     : https://prove2.me/theorems/144612b0-7440-53e2-b4ac-964050f777aa
-- title:
--   Neighborhood: fun Space self isomorphic
-- statement:
--   **Closing argument, step 2 (Exercise 8.25's main equation).** `D ≅ D → V` and `V × V ≅ V`
--   imply `D ≅ D → D`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise825Closing.lean#L65-L71
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise825Closing.lean#L65-L71

import Definitions.hex_b8.hex_86.Def_Scott1980_Neighborhood_Exercise825Congr
import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315
import Definitions.hex_5c.hex_f8.Def_Scott1980_Neighborhood_Exercise825Closing
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β : Type*} {D : NeighborhoodSystem α} {V : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.funSpace_self_isomorphic (hDV : D ≅ᴰ funSpace D V) (hVV : prod V V ≅ᴰ V) :
    D ≅ᴰ funSpace D D := by sorry
