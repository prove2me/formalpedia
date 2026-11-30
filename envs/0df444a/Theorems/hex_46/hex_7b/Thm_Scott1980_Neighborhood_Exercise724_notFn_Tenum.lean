-- Prove2me | Theorems.hex_46.hex_7b.Thm_Scott1980_Neighborhood_Exercise724_notFn_Tenum
-- name    : Scott1980.Neighborhood.Exercise724.notFn_Tenum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:24:15.112119+00:00
-- url     : https://prove2.me/theorems/467bd21f-35a8-50a6-a210-3f6388008f8f
-- title:
--   Exercise724: not Fn Tenum
-- statement:
--   The Exercise724 construction uses the not Fn Tenum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise724.lean#L1188-L1191
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise724.lean#L1188-L1191

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_17.hex_06.Def_Scott1980_Neighborhood_Exercise724
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise724
open NeighborhoodSystem Domain.Recursive
open Scott1980.Neighborhood.Example12 (Token zero one)

theorem Scott1980.Neighborhood.Exercise724.notFn_Tenum (n : ℕ) : notFn (Tenum n) = Tenum (notCode (min n 2)) := by sorry
