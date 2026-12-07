-- Prove2me | solution 2 for Scott1980.Neighborhood.triSys_master
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:14:33.862491+00:00
-- url     : https://prove2.me/submissions/2d3dffa7-0b3e-4188-ab92-5edfb46af00c

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_64.hex_f6.Def_Scott1980_Neighborhood_Exercise118
set_option autoImplicit true
set_option linter.unusedSimpArgs false
open Scott1980 Scott1980.Neighborhood
theorem solution : triSys.master = (Set.univ : Set (Fin 3)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
