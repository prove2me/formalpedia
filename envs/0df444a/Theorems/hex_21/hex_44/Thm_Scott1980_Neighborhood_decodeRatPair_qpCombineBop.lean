-- Prove2me | Theorems.hex_21.hex_44.Thm_Scott1980_Neighborhood_decodeRatPair_qpCombineBop
-- name    : Scott1980.Neighborhood.decodeRatPair_qpCombineBop
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:11:07.074145+00:00
-- url     : https://prove2.me/theorems/214468f1-4a08-54db-bb51-a117a1f91fec
-- title:
--   Neighborhood: decode Rat Pair qp Combine Bop
-- statement:
--   The Neighborhood construction uses the decode Rat Pair qp Combine Bop property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L82-L87
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L82-L87

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.decodeRatPair_qpCombineBop (e1 e2 : ℕ) :
    decodeRatPair (qpCombineBop (Nat.pair e1 e2))
      = ((decodeRatPair e1).1 ⊔ (decodeRatPair e2).1, (decodeRatPair e1).2 ⊓ (decodeRatPair e2).2) := by sorry
