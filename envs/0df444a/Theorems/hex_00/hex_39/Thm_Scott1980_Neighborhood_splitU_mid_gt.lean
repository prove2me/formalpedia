-- Prove2me | Theorems.hex_00.hex_39.Thm_Scott1980_Neighborhood_splitU_mid_gt
-- name    : Scott1980.Neighborhood.splitU_mid_gt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:59:09.665132+00:00
-- url     : https://prove2.me/theorems/00397100-a73c-433d-976e-cda500bd2c4b
-- title:
--   Neighborhood: split U mid gt
-- statement:
--   The Neighborhood construction uses the split U mid gt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitU.lean#L230-L237
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitU.lean#L230-L237

import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
import Definitions.hex_bf.hex_1c.Def_Scott1980_Neighborhood_SplitU
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive NeighborhoodSystem

theorem Scott1980.Neighborhood.splitU_mid_gt (n : ℕ) :
    (decodeRatPair (firstElemCode (canonCode n))).1 < decodeRat (splitMidCode n) := by sorry
