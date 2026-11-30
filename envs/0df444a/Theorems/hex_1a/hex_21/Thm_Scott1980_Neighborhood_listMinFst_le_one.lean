-- Prove2me | Theorems.hex_1a.hex_21.Thm_Scott1980_Neighborhood_listMinFst_le_one
-- name    : Scott1980.Neighborhood.listMinFst_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:18:45.893235+00:00
-- url     : https://prove2.me/theorems/1a21b2fb-f7f3-572f-a7af-82b65381c70f
-- title:
--   Neighborhood: list Min Fst le one
-- statement:
--   The Neighborhood construction uses the list Min Fst le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/UBisection2.lean#L150-L150
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/UBisection2.lean#L150-L150

import Definitions.hex_bf.hex_1c.Def_Scott1980_Neighborhood_SplitU
import Definitions.hex_de.hex_d3.Def_Scott1980_Neighborhood_Exercise812e
import Definitions.hex_b6.hex_d1.Def_Scott1980_Neighborhood_UBisection2
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive NeighborhoodSystem

theorem Scott1980.Neighborhood.listMinFst_le_one (L : List (ℚ × ℚ)) : listMinFst L ≤ 1 := by sorry
