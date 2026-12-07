-- Prove2me | solution 2 for Research.triCoordsWithin_two_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:25:59.845568+00:00
-- url     : https://prove2.me/submissions/b1020732-0613-4df3-ab95-840e365aa70a

module
public import Definitions.hex_5b.hex_77.Def_Research_Basic
public import Definitions.hex_51.hex_0b.Def_Research_TriangularShells
set_option autoImplicit true
@[expose] public section
public section
open Research
theorem solution : (triCoordsWithin 2).card = 6 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
