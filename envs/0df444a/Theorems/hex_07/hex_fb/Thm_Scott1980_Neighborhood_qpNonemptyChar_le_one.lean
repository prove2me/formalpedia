-- Prove2me | Theorems.hex_07.hex_fb.Thm_Scott1980_Neighborhood_qpNonemptyChar_le_one
-- name    : Scott1980.Neighborhood.qpNonemptyChar_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:12:39.097955+00:00
-- url     : https://prove2.me/theorems/07fb586f-ca16-51dd-8de4-18073ba7c284
-- title:
--   Neighborhood: qp Nonempty Char le one
-- statement:
--   The Neighborhood construction uses the qp Nonempty Char le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L419-L419
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L419-L419

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.qpNonemptyChar_le_one (c : ℕ) : qpNonemptyChar c ≤ 1 := by sorry
