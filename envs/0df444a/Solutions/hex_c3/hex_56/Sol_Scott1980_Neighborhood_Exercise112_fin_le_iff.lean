-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise112.fin_le_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:45:58.449338+00:00
-- url     : https://prove2.me/submissions/d35ff039-6517-4ead-a0a5-0c2cd5830fad

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_c6.hex_fa.Def_Scott1980_Neighborhood_Exercise112
import Theorems.hex_6a.hex_99.Thm_Scott1980_Neighborhood_NeighborhoodSystem_principal_le_iff


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise112
open Scott1980.Neighborhood NeighborhoodSystem
namespace Scott1980.Neighborhood.Exercise112
theorem _root_.solution (n m : ℕ) : fin n ≤ fin m ↔ n ≤ m := by
  rw [fin, fin, neighborhoodSystem.principal_le_iff, tail_subset_iff]
end Scott1980.Neighborhood.Exercise112
