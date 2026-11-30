-- Prove2me | Theorems.hex_1c.hex_f7.Thm_Scott1980_Neighborhood_U_noMinimal
-- name    : Scott1980.Neighborhood.U_noMinimal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:08:33.825303+00:00
-- url     : https://prove2.me/theorems/1cf78ecf-9746-5cc5-8609-ce78ee71f9a2
-- title:
--   Neighborhood: U no Minimal
-- statement:
--   The Neighborhood construction uses the U no Minimal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812c.lean#L158-L161
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812c.lean#L158-L161

import Definitions.hex_a1.hex_53.Def_Scott1980_Neighborhood_Exercise812
import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88
import Definitions.hex_30.hex_7a.Def_Scott1980_Neighborhood_Exercise812c
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem

theorem Scott1980.Neighborhood.U_noMinimal : U.NoMinimal := by sorry
