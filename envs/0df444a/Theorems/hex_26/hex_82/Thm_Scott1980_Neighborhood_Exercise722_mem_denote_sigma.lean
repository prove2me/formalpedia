-- Prove2me | Theorems.hex_26.hex_82.Thm_Scott1980_Neighborhood_Exercise722_mem_denote_sigma
-- name    : Scott1980.Neighborhood.Exercise722.mem_denote_sigma
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:50:20.35543+00:00
-- url     : https://prove2.me/theorems/2682d9f3-8c6f-5849-92b4-e93b4b58747c
-- title:
--   Exercise722: mem denote sigma
-- statement:
--   `denote .sigma = Σ` contains every word.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Regular.lean#L246-L246
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Regular.lean#L246-L246

import Definitions.hex_b3.hex_ca.Def_Scott1980_Neighborhood_Exercise722
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_70.hex_0a.Def_Scott1980_Neighborhood_Exercise722Regular
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722

theorem Scott1980.Neighborhood.Exercise722.mem_denote_sigma (w : List Bool) : w ∈ denote .sigma := by sorry
