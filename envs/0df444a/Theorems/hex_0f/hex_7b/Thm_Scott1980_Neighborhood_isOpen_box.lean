-- Prove2me | Theorems.hex_0f.hex_7b.Thm_Scott1980_Neighborhood_isOpen_box
-- name    : Scott1980.Neighborhood.isOpen_box
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:25:44.932772+00:00
-- url     : https://prove2.me/theorems/0f7b69ec-953d-47ba-a4a9-ca204c2b0ebb
-- title:
--   Neighborhood: is Open box
-- statement:
--   The Neighborhood construction uses the is Open box property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise813c.lean#L104-L105
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise813c.lean#L104-L105

import Definitions.hex_b6.hex_c6.Def_Scott1980_Neighborhood_Exercise813b
import Mathlib.Topology.Constructions
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Clopen
import Definitions.hex_c2.hex_c6.Def_Scott1980_Neighborhood_Exercise813c
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood

theorem Scott1980.Neighborhood.isOpen_box (I : Finset ℕ) (f : ℕ → Bool) : IsOpen (box I f) := by sorry
