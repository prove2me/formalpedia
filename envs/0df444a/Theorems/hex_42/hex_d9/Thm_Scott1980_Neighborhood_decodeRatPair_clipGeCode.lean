-- Prove2me | Theorems.hex_42.hex_d9.Thm_Scott1980_Neighborhood_decodeRatPair_clipGeCode
-- name    : Scott1980.Neighborhood.decodeRatPair_clipGeCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:03:23.074204+00:00
-- url     : https://prove2.me/theorems/42d94886-b24e-5ce7-8e7b-94c7bbdfc147
-- title:
--   Neighborhood: decode Rat Pair clip Ge Code
-- statement:
--   The Neighborhood construction uses the decode Rat Pair clip Ge Code property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitU.lean#L101-L104
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitU.lean#L101-L104

import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
import Definitions.hex_bf.hex_1c.Def_Scott1980_Neighborhood_SplitU
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive NeighborhoodSystem

theorem Scott1980.Neighborhood.decodeRatPair_clipGeCode (m e : ℕ) :
    decodeRatPair (clipGeCode (Nat.pair m e)) = qpClipGe (decodeRat m) (decodeRatPair e) := by sorry
