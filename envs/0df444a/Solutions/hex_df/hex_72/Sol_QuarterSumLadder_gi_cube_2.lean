-- Prove2me | solution 2 for QuarterSumLadder.gi_cube
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:08:42.849173+00:00
-- url     : https://prove2.me/submissions/8ce3eeac-a4e0-4eb2-99f5-0b8ac7c07200

module
public import Definitions.hex_6b.hex_d0.Def_QuarterSumLadder_Classes
public import Definitions.hex_77.hex_c2.Def_QuarterSumLadder_Counts
set_option autoImplicit true
@[expose] public section
public section
open QuarterSumLadder
open Finset
variable {p : ℕ} [hp : Fact p.Prime]
theorem solution : gi ^ 3 = -gi := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
