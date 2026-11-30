-- Prove2me | solution 1 for Scott1980.Neighborhood.ratLtCode_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:09:21.662471+00:00
-- url     : https://prove2.me/submissions/fcc97997-4705-4af3-868f-422036841205

import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive
namespace Scott1980.Neighborhood
theorem _root_.solution (t : ℕ) : ratLtCode t ≤ 1 := by unfold ratLtCode; omega
end Scott1980.Neighborhood
