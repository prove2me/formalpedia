-- Prove2me | Theorems.hex_0b.hex_4d.Thm_Scott1980_Neighborhood_Example14_neighborhoodSystem_elem01_maximal
-- name    : Scott1980.Neighborhood.Example14.neighborhoodSystem.elem01_maximal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:29:21.233566+00:00
-- url     : https://prove2.me/theorems/0b4daa89-e42f-574b-973c-4866412e9dc9
-- title:
--   neighborhood System: elem01 maximal
-- statement:
--   The neighborhood System construction uses the elem01 maximal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example14.lean#L853-L854
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example14.lean#L853-L854

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_29.hex_6e.Def_Scott1980_Neighborhood_Example14
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example14
open Scott1980.Neighborhood.Example14.neighborhoodSystem
open NeighborhoodSystem

theorem Scott1980.Neighborhood.Example14.neighborhoodSystem.elem01_maximal (x : neighborhoodSystem.Element) (h : elem01 ≤ x) : x = elem01 := by sorry
