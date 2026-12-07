-- Prove2me | solution 2 for ColomboGeneralK2.perfectShufflePerm_sign_two
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:05:28.16051+00:00
-- url     : https://prove2.me/submissions/2d940fc6-a1ea-459f-bd20-79872e7c369e

import Definitions.hex_a3.hex_58.Def_ColomboGeneralK2_OddDeBruijnSignatures
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.GroupTheory.Perm.Fin
import Definitions.hex_92.hex_d8.Def_ColomboGeneralK2_OddDeBruijnShuffle
set_option autoImplicit true
open ColomboGeneralK2
open scoped BigOperators
noncomputable section
theorem solution :
    Equiv.Perm.sign (perfectShufflePerm 2) = -1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
