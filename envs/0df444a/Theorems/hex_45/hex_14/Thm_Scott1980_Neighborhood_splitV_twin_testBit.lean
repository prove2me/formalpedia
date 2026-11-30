-- Prove2me | Theorems.hex_45.hex_14.Thm_Scott1980_Neighborhood_splitV_twin_testBit
-- name    : Scott1980.Neighborhood.splitV_twin_testBit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:33:57.164364+00:00
-- url     : https://prove2.me/theorems/4514d34c-cc52-585e-81c9-e2341bc838c4
-- title:
--   Neighborhood: split V twin test Bit
-- statement:
--   **The twin-bit fact.** `myUpsample`'s duplication structure means *any* set bit `ℓ₀ < 2^(k+1)`
--   of the upsampled mask has a genuine twin at `ℓ₀ ^^^ 2^k` (also set): reduce both `ℓ₀` and its twin
--   mod `2^k` (they agree there, `hmod`, since `xor`-ing in `2^k` only ever touches bit `k`), then
--   transport the resulting `m`-level membership fact back up to `M`'s level via
--   `levelSet_myUpsample`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitV.lean#L351-L382
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitV.lean#L351-L382

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
import Definitions.hex_c6.hex_38.Def_Scott1980_Neighborhood_MinLevel
import Definitions.hex_68.hex_73.Def_Scott1980_Neighborhood_SplitV
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.splitV_twin_testBit (n : ℕ) :
    (splitVUpsampled n).testBit (splitVBit n ^^^ 2 ^ splitVMinLevel n) = true := by sorry
