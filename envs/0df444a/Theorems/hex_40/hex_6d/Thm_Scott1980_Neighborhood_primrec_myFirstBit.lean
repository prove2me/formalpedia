-- Prove2me | Theorems.hex_40.hex_6d.Thm_Scott1980_Neighborhood_primrec_myFirstBit
-- name    : Scott1980.Neighborhood.primrec_myFirstBit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:29:25.840182+00:00
-- url     : https://prove2.me/theorems/406d5d82-4614-52dc-84bd-3dab8f091efc
-- title:
--   Neighborhood: primrec my First Bit
-- statement:
--   The Neighborhood construction uses the primrec my First Bit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitV.lean#L45-L66
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitV.lean#L45-L66

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
import Definitions.hex_c6.hex_38.Def_Scott1980_Neighborhood_MinLevel
import Definitions.hex_68.hex_73.Def_Scott1980_Neighborhood_SplitV
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.primrec_myFirstBit : Nat.Primrec (fun t => myFirstBit t.unpair.1 t.unpair.2) := by sorry
