-- Prove2me | Theorems.hex_47.hex_67.Thm_Scott1980_Neighborhood_VX_splitVRight
-- name    : Scott1980.Neighborhood.VX_splitVRight
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:22:33.581976+00:00
-- url     : https://prove2.me/theorems/47672b55-3d02-5b49-90e2-c819aeae98d7
-- title:
--   Neighborhood: VX split VRight
-- statement:
--   **`splitVRight` realizes `Z := levelSet (k+1) (M ^^^ 2^ℓ₀)`**, `V_no_minimal`'s "right" half.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitV.lean#L424-L434
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitV.lean#L424-L434

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
import Definitions.hex_c6.hex_38.Def_Scott1980_Neighborhood_MinLevel
import Definitions.hex_68.hex_73.Def_Scott1980_Neighborhood_SplitV
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.VX_splitVRight (n : ℕ) :
    VX (splitVRight n) =
      levelSet (splitVMinLevel n + 1) (myClearBit (splitVUpsampled n) (splitVBit n)) := by sorry
