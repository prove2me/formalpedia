-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise425.relateNToC1_bot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:34:52.934332+00:00
-- url     : https://prove2.me/submissions/ca9f1336-11d2-40f1-9b2f-ab88dae3e655

import Definitions.hex_f0.hex_1a.Def_Scott1980_Neighborhood_Example43
import Mathlib.Tactic
import Definitions.hex_42.hex_aa.Def_Scott1980_Neighborhood_Exercise425
import Theorems.hex_88.hex_f9.Thm_Scott1980_Neighborhood_Example43_constLiftN_bot


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise425
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
namespace Scott1980.Neighborhood.Exercise425
theorem _root_.solution : relateNToC1.toElementMap Example43.N.bot = C1.bot :=
  Example43.constLiftN_bot C1 oneElem
end Scott1980.Neighborhood.Exercise425
