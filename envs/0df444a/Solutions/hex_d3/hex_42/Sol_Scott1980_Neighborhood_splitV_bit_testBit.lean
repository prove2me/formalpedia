-- Prove2me | solution 1 for Scott1980.Neighborhood.splitV_bit_testBit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:20:07.159383+00:00
-- url     : https://prove2.me/submissions/0875f98d-77b9-4a2c-8af7-773e5075cd68

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
import Definitions.hex_c6.hex_38.Def_Scott1980_Neighborhood_MinLevel
import Definitions.hex_68.hex_73.Def_Scott1980_Neighborhood_SplitV
import Theorems.hex_31.hex_ed.Thm_Scott1980_Neighborhood_myFirstBit_testBit
import Theorems.hex_0c.hex_94.Thm_Scott1980_Neighborhood_splitV_mask_nonempty

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive
namespace Scott1980.Neighborhood
theorem _root_.solution (n : ℕ) : (splitVUpsampled n).testBit (splitVBit n) = true :=
  myFirstBit_testBit (splitV_mask_nonempty n)
end Scott1980.Neighborhood
