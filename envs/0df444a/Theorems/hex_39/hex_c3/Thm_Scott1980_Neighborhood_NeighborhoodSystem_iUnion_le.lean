-- Prove2me | Theorems.hex_39.hex_c3.Thm_Scott1980_Neighborhood_NeighborhoodSystem_iUnion_le
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.iUnion_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:30:42.18323+00:00
-- url     : https://prove2.me/theorems/39c3286c-ff69-5699-99c6-865a9647da0c
-- title:
--   Neighborhood System: i Union le
-- statement:
--   `⋃ₙ xₙ` is the **least** upper bound: anything approximated by all `xₙ` approximates the
--   union from above.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem111.lean#L89-L92
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem111.lean#L89-L92

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Order.Monotone.Basic
import Definitions.hex_79.hex_e7.Def_Scott1980_Neighborhood_Theorem111
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.NeighborhoodSystem.iUnion_le (x : ℕ → V.Element) (hmono : Monotone x) (y : V.Element)
    (h : ∀ n, x n ≤ y) : V.iUnion x hmono ≤ y := by sorry
