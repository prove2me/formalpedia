-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise112.mem_top
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:01:09.604438+00:00
-- url     : https://prove2.me/submissions/6daf1a95-b957-4791-9cd2-d28c75237366

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_c6.hex_fa.Def_Scott1980_Neighborhood_Exercise112
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise112
open Scott1980.Neighborhood NeighborhoodSystem
theorem solution {X : Set ℕ} : top.mem X ↔ neighborhoodSystem.mem X := by 
  exact Iff.rfl
