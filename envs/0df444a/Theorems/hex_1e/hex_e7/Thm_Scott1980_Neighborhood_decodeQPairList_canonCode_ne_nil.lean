-- Prove2me | Theorems.hex_1e.hex_e7.Thm_Scott1980_Neighborhood_decodeQPairList_canonCode_ne_nil
-- name    : Scott1980.Neighborhood.decodeQPairList_canonCode_ne_nil
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:53:33.284809+00:00
-- url     : https://prove2.me/theorems/1ee77f8d-e7c3-5bf0-a879-a04543e15d1f
-- title:
--   Neighborhood: decode QPair List canon Code ne nil
-- statement:
--   `decodeQPairList (canonCode c)` is never empty (it always contains at least the fallback
--   pair `(0,1)`, or a genuine clipped pair).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/UComputablePresentation.lean#L350-L365
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/UComputablePresentation.lean#L350-L365

import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive NeighborhoodSystem

theorem Scott1980.Neighborhood.decodeQPairList_canonCode_ne_nil (c : ℕ) : decodeQPairList (canonCode c) ≠ [] := by sorry
