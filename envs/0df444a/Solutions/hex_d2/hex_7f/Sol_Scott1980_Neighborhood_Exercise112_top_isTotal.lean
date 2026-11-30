-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise112.top_isTotal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:48:21.470822+00:00
-- url     : https://prove2.me/submissions/b59020e8-aea7-451c-b66e-54a304951941

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_c6.hex_fa.Def_Scott1980_Neighborhood_Exercise112
import Theorems.hex_c2.hex_d7.Thm_Scott1980_Neighborhood_Exercise112_le_top

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise112
open Scott1980.Neighborhood NeighborhoodSystem
namespace Scott1980.Neighborhood.Exercise112
theorem _root_.solution : neighborhoodSystem.IsTotal top :=
  fun y _ => le_top y
end Scott1980.Neighborhood.Exercise112
