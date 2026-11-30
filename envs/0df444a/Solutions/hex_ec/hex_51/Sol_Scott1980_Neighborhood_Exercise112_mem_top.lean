-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise112.mem_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:30:39.538149+00:00
-- url     : https://prove2.me/submissions/cf539b45-2e0e-4f99-aed2-11cf8ea48eb9

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_c6.hex_fa.Def_Scott1980_Neighborhood_Exercise112

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise112
open Scott1980.Neighborhood NeighborhoodSystem
namespace Scott1980.Neighborhood.Exercise112
theorem _root_.solution {X : Set ℕ} : top.mem X ↔ neighborhoodSystem.mem X := Iff.rfl
end Scott1980.Neighborhood.Exercise112
