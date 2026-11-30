-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise418.zero_ne_succMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:32:42.779963+00:00
-- url     : https://prove2.me/submissions/3463753b-b8bc-4ff4-b19b-1b47c4c0466e

import Definitions.hex_f0.hex_1a.Def_Scott1980_Neighborhood_Example43
import Definitions.hex_5f.hex_ce.Def_Scott1980_Neighborhood_Exercise418
import Theorems.hex_8e.hex_52.Thm_Scott1980_Neighborhood_Exercise418_natElem_zero_ne_succ
import Theorems.hex_0e.hex_7e.Thm_Scott1980_Neighborhood_Example43_succMap_natElem


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise418
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap Example43
namespace Scott1980.Neighborhood.Exercise418
theorem _root_.solution (n : ℕ) : natElem 0 ≠ succMap.toElementMap (natElem n) := by
  rw [succMap_natElem]
  exact natElem_zero_ne_succ n
end Scott1980.Neighborhood.Exercise418
