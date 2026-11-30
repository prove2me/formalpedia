-- Prove2me | Theorems.hex_1c.hex_23.Thm_Scott1980_Neighborhood_prod_self_isomorphic
-- name    : Scott1980.Neighborhood.prod_self_isomorphic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:54:43.393477+00:00
-- url     : https://prove2.me/theorems/1c232283-360b-5322-9ea7-b009bbf65b25
-- title:
--   Neighborhood: prod self isomorphic
-- statement:
--   **Closing argument, step 1.** `D ≅ D → V` and `V × V ≅ V` imply `D × D ≅ D`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise825Closing.lean#L58-L61
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise825Closing.lean#L58-L61

import Definitions.hex_b8.hex_86.Def_Scott1980_Neighborhood_Exercise825Congr
import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315
import Definitions.hex_5c.hex_f8.Def_Scott1980_Neighborhood_Exercise825Closing
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β : Type*} {D : NeighborhoodSystem α} {V : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.prod_self_isomorphic (hDV : D ≅ᴰ funSpace D V) (hVV : prod V V ≅ᴰ V) :
    prod D D ≅ᴰ D := by sorry
