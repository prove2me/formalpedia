-- Prove2me | Theorems.hex_0c.hex_94.Thm_Scott1980_Neighborhood_splitV_mask_nonempty
-- name    : Scott1980.Neighborhood.splitV_mask_nonempty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:23:21.438448+00:00
-- url     : https://prove2.me/theorems/0c94bc0f-7f19-4e49-9a26-e9afa19c383d
-- title:
--   Neighborhood: split V mask nonempty
-- statement:
--   `splitVUpsampled n`'s mask always has *some* set bit below `2^(k+1)` — inherited from
--   `VX n` always being non-empty (`VX_nonempty`), transported to the *minimal* presentation via
--   `levelSet_splitVMin`, then one level up via `levelSet_myUpsample`. Feeds
--   `myFirstBit_lt`/`myFirstBit_testBit`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitV.lean#L331-L338
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitV.lean#L331-L338

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
import Definitions.hex_c6.hex_38.Def_Scott1980_Neighborhood_MinLevel
import Definitions.hex_68.hex_73.Def_Scott1980_Neighborhood_SplitV
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.splitV_mask_nonempty (n : ℕ) :
    ∃ ℓ < 2 ^ (splitVMinLevel n + 1), (splitVUpsampled n).testBit ℓ = true := by sorry
