-- Prove2me | Theorems.hex_15.hex_97.Thm_Scott1980_Neighborhood_isFinitary_piU_of_isFinitary_piD
-- name    : Scott1980.Neighborhood.isFinitary_piU_of_isFinitary_piD
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:48:53.762935+00:00
-- url     : https://prove2.me/theorems/159775e2-3722-5548-acf7-fef2e4e048db
-- title:
--   Neighborhood: is Finitary pi U of is Finitary pi D
-- statement:
--   **Exercise 8.27(b)(0), corollary: if `piD d` is finitary then so is `piU d`.** Mirrors
--   `isFinitary_subU`'s use of `subUFixIso`. This is the reduction Exercise 8.27(b)(1)–(b)(4) will
--   target: it suffices to prove `IsFinitary (piD d)` for `d` polymorphic.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L435-L438
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L435-L438

import Definitions.hex_d4.hex_22.Def_Scott1980_Neighborhood_Exercise826
import Definitions.hex_fb.hex_5c.Def_Scott1980_Neighborhood_Exercise821
import Definitions.hex_42.hex_84.Def_Scott1980_Neighborhood_Exercise827
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.isFinitary_piU_of_isFinitary_piD {d : ApproximableMap U U} (h : IsFinitary (piD d)) :
    IsFinitary (piU d) := by sorry
