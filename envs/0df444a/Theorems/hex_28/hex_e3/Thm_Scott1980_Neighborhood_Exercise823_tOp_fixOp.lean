-- Prove2me | Theorems.hex_28.hex_e3.Thm_Scott1980_Neighborhood_Exercise823_tOp_fixOp
-- name    : Scott1980.Neighborhood.Exercise823.tOp_fixOp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:07:17.451455+00:00
-- url     : https://prove2.me/theorems/28e3fbc0-3e4c-547f-b77a-8646c2366715
-- title:
--   Exercise823: t Op fix Op
-- statement:
--   **`‖t‖` is a genuine (not merely approximate) fixed point of `t`.**
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise823.lean#L261-L264
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise823.lean#L261-L264

import Definitions.hex_30.hex_7d.Def_Scott1980_Neighborhood_Theorem86
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315
import Definitions.hex_51.hex_9e.Def_Scott1980_Neighborhood_Exercise816
import Definitions.hex_64.hex_c5.Def_Scott1980_Neighborhood_Exercise823
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Sub8_6
open Scott1980.Neighborhood.Exercise823
variable {α : Type} {E : NeighborhoodSystem α}

theorem Scott1980.Neighborhood.Exercise823.tOp_fixOp (t : ApproximableMap (funSpace E E) (funSpace E E)) :
    tOp t (fixOp t) = fixOp t := by sorry
