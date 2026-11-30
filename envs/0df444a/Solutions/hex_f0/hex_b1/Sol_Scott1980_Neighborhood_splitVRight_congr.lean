-- Prove2me | solution 1 for Scott1980.Neighborhood.splitVRight_congr
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:18:55.575011+00:00
-- url     : https://prove2.me/submissions/21a00e14-092b-47b3-aa58-79c311134a3e

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
import Definitions.hex_c6.hex_38.Def_Scott1980_Neighborhood_MinLevel
import Definitions.hex_68.hex_73.Def_Scott1980_Neighborhood_SplitV
import Theorems.hex_54.hex_ad.Thm_Scott1980_Neighborhood_splitVRight_eq_of_congr

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive
namespace Scott1980.Neighborhood
theorem _root_.solution {n n' : ℕ} (hn : VX n = VX n') :
    VX (splitVRight n) = VX (splitVRight n') := by
  rw [splitVRight_eq_of_congr hn]
end Scott1980.Neighborhood
