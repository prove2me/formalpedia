-- Prove2me | Theorems.hex_36.hex_52.Thm_Scott1980_Neighborhood_myTestBit_le_one
-- name    : Scott1980.Neighborhood.myTestBit_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:26:49.492134+00:00
-- url     : https://prove2.me/theorems/3652b676-c157-5e2c-b948-c3cf0df190da
-- title:
--   Neighborhood: my Test Bit le one
-- statement:
--   The Neighborhood construction uses the my Test Bit le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/LevelSetPrimrec.lean#L117-L119
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/LevelSetPrimrec.lean#L117-L119

import Definitions.hex_a1.hex_53.Def_Scott1980_Neighborhood_Exercise812
import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive NeighborhoodSystem

theorem Scott1980.Neighborhood.myTestBit_le_one (m ℓ : ℕ) : myTestBit m ℓ ≤ 1 := by sorry
