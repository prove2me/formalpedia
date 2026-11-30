-- Prove2me | solution 1 for Scott1980.Neighborhood.isPeriodicMask_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:21:35.68474+00:00
-- url     : https://prove2.me/submissions/252404d6-f2ad-4dc6-b08b-ade350f635a0

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
import Definitions.hex_c6.hex_38.Def_Scott1980_Neighborhood_MinLevel
import Theorems.hex_ac.hex_28.Thm_Domain_Recursive_isZero_le_one


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive
namespace Scott1980.Neighborhood
theorem _root_.solution (k j m : ℕ) : isPeriodicMask k j m ≤ 1 := isZero_le_one _
end Scott1980.Neighborhood
