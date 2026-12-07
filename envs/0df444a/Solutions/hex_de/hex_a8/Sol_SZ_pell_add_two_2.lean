-- Prove2me | solution 2 for SZ.pell_add_two
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:18:40.496812+00:00
-- url     : https://prove2.me/submissions/848aaa57-4731-496c-8ccb-2c53775b16f2

import Definitions.hex_2b.hex_66.Def_SZ_PellDesign
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Definitions.hex_19.hex_81.Def_SZ_Silver
set_option autoImplicit false
open SZ
open Real
theorem solution (n : ℕ) : pell (n + 2) = 2 * pell (n + 1) + pell n := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
