-- Prove2me | Theorems.hex_3b.hex_48.Thm_Scott1980_Neighborhood_Exercise418_not_N_mem_empty
-- name    : Scott1980.Neighborhood.Exercise418.not_N_mem_empty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:00:57.276033+00:00
-- url     : https://prove2.me/theorems/3b4888f9-1b0d-5892-9273-15edaaeb6c05
-- title:
--   Exercise418: not N mem empty
-- statement:
--   `∅` is not a neighbourhood of `N`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise418.lean#L37-L41
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise418.lean#L37-L41

import Definitions.hex_f0.hex_1a.Def_Scott1980_Neighborhood_Example43
import Definitions.hex_5f.hex_ce.Def_Scott1980_Neighborhood_Exercise418
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise418
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap Example43

theorem Scott1980.Neighborhood.Exercise418.not_N_mem_empty : ¬ N.mem (∅ : Set ℕ) := by sorry
