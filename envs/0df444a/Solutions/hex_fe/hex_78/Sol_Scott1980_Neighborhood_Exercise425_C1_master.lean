-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise425.C1_master
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:00:53.868016+00:00
-- url     : https://prove2.me/submissions/ec07bcb6-c8b8-4881-9bd8-80ba590d3dcc

import Definitions.hex_f0.hex_1a.Def_Scott1980_Neighborhood_Example43
import Mathlib.Tactic
import Definitions.hex_42.hex_aa.Def_Scott1980_Neighborhood_Exercise425

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise425
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
namespace Scott1980.Neighborhood.Exercise425
theorem _root_.solution : C1.master = (Set.univ : Set ℕ) := rfl
end Scott1980.Neighborhood.Exercise425
