-- Prove2me | solution 2 for N4Code.swapVal01_3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:08:55.768076+00:00
-- url     : https://prove2.me/submissions/29683446-f4e7-472a-a4d8-32f168eaf4f4

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
theorem solution : swapVal01 3 = 3 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
