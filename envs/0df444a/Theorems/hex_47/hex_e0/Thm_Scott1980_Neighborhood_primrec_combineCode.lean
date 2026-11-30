-- Prove2me | Theorems.hex_47.hex_e0.Thm_Scott1980_Neighborhood_primrec_combineCode
-- name    : Scott1980.Neighborhood.primrec_combineCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:11:10.612627+00:00
-- url     : https://prove2.me/theorems/47e0543a-d3b9-5863-8c30-a262380482d5
-- title:
--   Neighborhood: primrec combine Code
-- statement:
--   The Neighborhood construction uses the primrec combine Code property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L92-L93
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L92-L93

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.primrec_combineCode : Nat.Primrec (fun t => combineCode t.unpair.1 t.unpair.2) := by sorry
