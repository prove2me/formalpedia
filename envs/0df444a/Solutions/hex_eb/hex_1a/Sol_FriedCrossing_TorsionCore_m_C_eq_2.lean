-- Prove2me | solution 2 for FriedCrossing.TorsionCore.m_C_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:55:29.221286+00:00
-- url     : https://prove2.me/submissions/83c5a757-27c4-452d-9f89-be0dbdce513c

import Definitions.hex_b2.hex_f7.Def_B1s_fried_statement_defs_9_14
import Definitions.hex_01.hex_bb.Def_B1s_fried_crossing_9_03
set_option autoImplicit true
set_option linter.style.header false
open FriedCrossing
open Filter Topology Matrix
open FriedCrossing.TorsionCore
variable {K : Type*} [Field K]
theorem solution : (m_C : ℤ) = (0 + 1 * (1 - 1) + 3 * (3 + 1)) / 2 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
