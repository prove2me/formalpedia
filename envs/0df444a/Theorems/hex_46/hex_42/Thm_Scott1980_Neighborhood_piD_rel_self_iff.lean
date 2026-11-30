-- Prove2me | Theorems.hex_46.hex_42.Thm_Scott1980_Neighborhood_piD_rel_self_iff
-- name    : Scott1980.Neighborhood.piD_rel_self_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:58:04.385069+00:00
-- url     : https://prove2.me/theorems/46421b89-0c01-5e33-9e77-1dab922decb5
-- title:
--   Neighborhood: pi D rel self iff
-- statement:
--   **Exercise 8.27(b)(2), specialized to self-relation** (the shape Theorem 8.5's formula (ii)
--   actually tests, `a.rel X X`): combines (a) and (b) into the single membership-test formula that
--   Exercise 8.27(b)(3) will chain through `subU`'s and each `D'_s`'s own formula (ii).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L516-L519
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L516-L519

import Definitions.hex_d4.hex_22.Def_Scott1980_Neighborhood_Exercise826
import Definitions.hex_fb.hex_5c.Def_Scott1980_Neighborhood_Exercise821
import Definitions.hex_42.hex_84.Def_Scott1980_Neighborhood_Exercise827
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.piD_rel_self_iff (d : ApproximableMap U U) {X : Set (ApproximableMap U U)} :
    (piD d).rel X X ↔ ∃ hX : (funSpace U U).mem X, gSection (piDUncurried d) hX ∈ X := by sorry
