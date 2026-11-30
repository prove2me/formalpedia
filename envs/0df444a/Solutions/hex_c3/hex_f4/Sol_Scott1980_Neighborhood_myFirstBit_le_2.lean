-- Prove2me | solution 2 for Scott1980.Neighborhood.myFirstBit_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:17:21.150133+00:00
-- url     : https://prove2.me/submissions/9d55a37c-5f55-4fbb-bc8a-a3203007c7d0

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
import Definitions.hex_c6.hex_38.Def_Scott1980_Neighborhood_MinLevel
import Definitions.hex_68.hex_73.Def_Scott1980_Neighborhood_SplitV
import Theorems.hex_68.hex_3b.Thm_Scott1980_Neighborhood_myFirstBit_spec

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive
namespace Scott1980.Neighborhood
theorem _root_.solution (m N : ℕ) : myFirstBit m N ≤ N := by
  rcases myFirstBit_spec m N with ⟨h, -, -⟩ | ⟨h, -⟩ <;> omega
end Scott1980.Neighborhood
