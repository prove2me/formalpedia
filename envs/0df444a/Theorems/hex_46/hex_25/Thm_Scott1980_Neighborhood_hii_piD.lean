-- Prove2me | Theorems.hex_46.hex_25.Thm_Scott1980_Neighborhood_hii_piD
-- name    : Scott1980.Neighborhood.hii_piD
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:58:41.69516+00:00
-- url     : https://prove2.me/theorems/46256818-b084-5ce6-b043-88e3e7dba546
-- title:
--   Neighborhood: hii pi D
-- statement:
--   **Exercise 8.27(b)(3), in full: `piD d` satisfies Scott's step-closure formula (ii), for *any*
--   `d` at all** (`d`'s polymorphism is not needed). Combines the reduction (b)(3)(a) with the easy
--   (`hii_easy_direction`) and now-closed hard (`hii_hard_direction`) halves.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L807-L817
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L807-L817

import Definitions.hex_d4.hex_22.Def_Scott1980_Neighborhood_Exercise826
import Definitions.hex_fb.hex_5c.Def_Scott1980_Neighborhood_Exercise821
import Definitions.hex_42.hex_84.Def_Scott1980_Neighborhood_Exercise827
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.hii_piD (d : ApproximableMap U U) (x : (funSpace U U).Element)
    {Y : Set (ApproximableMap U U)} :
    ((piD d).toElementMap x).mem Y ↔
      (funSpace U U).mem Y ∧ ∃ X, x.mem X ∧ X ⊆ Y ∧ (piD d).rel X X := by sorry
