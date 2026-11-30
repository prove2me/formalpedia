-- Prove2me | Theorems.hex_19.hex_3a.Thm_Scott1980_Neighborhood_Exercise114_ns_mem
-- name    : Scott1980.Neighborhood.Exercise114.ns_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:10:13.332082+00:00
-- url     : https://prove2.me/theorems/193a8dba-e379-579b-b0de-a4cb6676e6b9
-- title:
--   Exercise114: ns mem
-- statement:
--   The Exercise114 construction uses the ns mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise114.lean#L68-L68
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise114.lean#L68-L68

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic
import Definitions.hex_8b.hex_09.Def_Scott1980_Neighborhood_Exercise114
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise114
open Scott1980.Neighborhood NeighborhoodSystem

theorem Scott1980.Neighborhood.Exercise114.ns_mem {X : Set ℕ} : neighborhoodSystem.mem X ↔ mem X := by sorry
