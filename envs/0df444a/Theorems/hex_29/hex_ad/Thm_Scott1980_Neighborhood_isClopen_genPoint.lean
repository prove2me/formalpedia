-- Prove2me | Theorems.hex_29.hex_ad.Thm_Scott1980_Neighborhood_isClopen_genPoint
-- name    : Scott1980.Neighborhood.isClopen_genPoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:24:40.88791+00:00
-- url     : https://prove2.me/theorems/29ad2e13-7d2c-5326-998e-38a8eb894de1
-- title:
--   Neighborhood: is Clopen gen Point
-- statement:
--   The Neighborhood construction uses the is Clopen gen Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise813c.lean#L56-L57
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise813c.lean#L56-L57

import Definitions.hex_b6.hex_c6.Def_Scott1980_Neighborhood_Exercise813b
import Mathlib.Topology.Constructions
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Clopen
import Definitions.hex_c2.hex_c6.Def_Scott1980_Neighborhood_Exercise813c
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood

theorem Scott1980.Neighborhood.isClopen_genPoint (i : ℕ) : IsClopen (genPoint i) := by sorry
