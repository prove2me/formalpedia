-- Prove2me | Theorems.hex_30.hex_9f.Thm_Scott1980_Neighborhood_mem_decodeQPairList_clipLtListCode
-- name    : Scott1980.Neighborhood.mem_decodeQPairList_clipLtListCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:03:32.98277+00:00
-- url     : https://prove2.me/theorems/309f7b9d-7b99-5378-b5b7-d0634bb8c020
-- title:
--   Neighborhood: mem decode QPair List clip Lt List Code
-- statement:
--   The Neighborhood construction uses the mem decode QPair List clip Lt List Code property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitU.lean#L134-L146
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitU.lean#L134-L146

import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
import Definitions.hex_bf.hex_1c.Def_Scott1980_Neighborhood_SplitU
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive NeighborhoodSystem

theorem Scott1980.Neighborhood.mem_decodeQPairList_clipLtListCode (m c : ℕ) (p : ℚ × ℚ) :
    p ∈ decodeQPairList (clipLtListCode m c) ↔
      ∃ p0 ∈ decodeQPairList c, p = qpClipLt (decodeRat m) p0 := by sorry
