-- Prove2me | Theorems.hex_17.hex_ba.Thm_Scott1980_Neighborhood_isPeriodicMask_iff
-- name    : Scott1980.Neighborhood.isPeriodicMask_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:21:43.916135+00:00
-- url     : https://prove2.me/theorems/17ba3432-9afb-5a87-9ce5-a880805ffe1e
-- title:
--   Neighborhood: is Periodic Mask iff
-- statement:
--   **The key correctness fact for `isPeriodicMask`**: it decides genuine presentability of
--   `levelSet k m` at the smaller level `j`, via `m`'s own bits.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/MinLevel.lean#L102-L115
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/MinLevel.lean#L102-L115

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
import Definitions.hex_c6.hex_38.Def_Scott1980_Neighborhood_MinLevel
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.isPeriodicMask_iff {k j m : ℕ} (hj : j ≤ k) :
    isPeriodicMask k j m = 1 ↔ levelSet k m = levelSet j m := by sorry
