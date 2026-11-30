-- Prove2me | Theorems.hex_1a.hex_c8.Thm_Scott1980_Neighborhood_minLevel_isPeriodicMask
-- name    : Scott1980.Neighborhood.minLevel_isPeriodicMask
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:27:31.631871+00:00
-- url     : https://prove2.me/theorems/1ac818b3-e44f-5de0-a5f2-fefcdf25dd48
-- title:
--   Neighborhood: min Level is Periodic Mask
-- statement:
--   **`minLevel k m` genuinely witnesses presentability at its own value.**
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/MinLevel.lean#L234-L238
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/MinLevel.lean#L234-L238

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
import Definitions.hex_c6.hex_38.Def_Scott1980_Neighborhood_MinLevel
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.minLevel_isPeriodicMask (k m : ℕ) : isPeriodicMask k (minLevel k m) m = 1 := by sorry
