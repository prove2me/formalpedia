-- Prove2me | Theorems.hex_32.hex_8d.Thm_Scott1980_Neighborhood_Exercise115_stem_three_chain
-- name    : Scott1980.Neighborhood.Exercise115.stem_three_chain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:16:09.033905+00:00
-- url     : https://prove2.me/theorems/328d001b-bbeb-5ae0-929a-d8edf65704d3
-- title:
--   Exercise115: stem three chain
-- statement:
--   **Stem contains a strict 3-chain** `⊥ = ↑ℕ ⊏ ↑{0,1} ⊏ ↑{0}` — the structural feature that
--   distinguishes it from `flat`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise115.lean#L210-L221
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise115.lean#L210-L221

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_f4.hex_2c.Def_Scott1980_Neighborhood_Exercise115
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise115
open Scott1980.Neighborhood NeighborhoodSystem

theorem Scott1980.Neighborhood.Exercise115.stem_three_chain : ∃ a b c : stem.Element, a < b ∧ b < c := by sorry
