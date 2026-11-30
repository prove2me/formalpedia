-- Prove2me | Theorems.hex_28.hex_a2.Thm_Scott1980_Neighborhood_presentedIntervals_decodeQPairList_clipLtListCode
-- name    : Scott1980.Neighborhood.presentedIntervals_decodeQPairList_clipLtListCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:55:10.641539+00:00
-- url     : https://prove2.me/theorems/28a22eb5-d28e-4950-90cd-f5db567cf1ea
-- title:
--   Neighborhood: presented Intervals decode QPair List clip Lt List Code
-- statement:
--   The Neighborhood construction uses the presented Intervals decode QPair List clip Lt List Code property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitU.lean#L162-L169
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitU.lean#L162-L169

import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
import Definitions.hex_bf.hex_1c.Def_Scott1980_Neighborhood_SplitU
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive NeighborhoodSystem

theorem Scott1980.Neighborhood.presentedIntervals_decodeQPairList_clipLtListCode (m c : ℕ) :
    presentedIntervals (decodeQPairList (clipLtListCode m c)) =
      presentedIntervals (decodeQPairList c) ∩ Set.Iio (decodeRat m) := by sorry
