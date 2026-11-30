-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise421.leOp_monotone
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:33:25.64821+00:00
-- url     : https://prove2.me/submissions/cd66b379-2708-4fe5-8290-259e7f060e24

import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Mathlib.Tactic
import Definitions.hex_08.hex_76.Def_Scott1980_Neighborhood_Exercise421

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise421
open Scott1980.Neighborhood.Exercise414
namespace Scott1980.Neighborhood.Exercise421
theorem _root_.solution : Monotone leOp := by
  intro u v huv p hp
  rcases hp with hp | ⟨m, hm, hpm⟩
  · exact Or.inl hp
  · exact Or.inr ⟨m, huv hm, hpm⟩
end Scott1980.Neighborhood.Exercise421
