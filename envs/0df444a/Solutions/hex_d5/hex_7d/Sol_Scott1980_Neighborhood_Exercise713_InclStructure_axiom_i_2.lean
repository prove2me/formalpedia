-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise713.InclStructure.axiom_i
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T05:13:21.353186+00:00
-- url     : https://prove2.me/submissions/fc5ffcc1-47e3-423f-bb57-a4403101a79b

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_ab.hex_1b.Def_Scott1980_Neighborhood_Exercise713
import Mathlib.Tactic
set_option maxHeartbeats 1000000

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise713
open NeighborhoodSystem Domain.Recursive
open Scott1980.Neighborhood.Exercise713.InclStructure
variable (I : InclStructure)
theorem _root_.solution (n : ℕ) : I.INCL n n  := by
  exact I.incl_refl n

