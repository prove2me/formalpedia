-- Prove2me | solution 2 for ShannonColouring.shannon_bound_three
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:14.127595+00:00
-- url     : https://prove2.me/submissions/f83a4c8d-3555-45f0-be3f-4592f5feb8d9

module
public import Definitions.hex_b9.hex_ac.Def_ShannonColouring_Shannon
public import Definitions.hex_85.hex_93.Def_ShannonColouring_Sharp
public import Definitions.hex_4a.hex_af.Def_ShannonColouring_Sanity
set_option autoImplicit true
@[expose] public section
public section
open ShannonColouring
theorem solution : 3 * 3 / 2 = 4 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
