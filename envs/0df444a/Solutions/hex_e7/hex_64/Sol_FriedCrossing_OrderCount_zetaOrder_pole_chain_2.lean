-- Prove2me | solution 2 for FriedCrossing.OrderCount.zetaOrder_pole_chain
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:26:14.455833+00:00
-- url     : https://prove2.me/submissions/2668ad5a-9d62-4183-8354-1ae24e074206

import Definitions.hex_b2.hex_f7.Def_B1s_fried_statement_defs_9_14
import Definitions.hex_01.hex_bb.Def_B1s_fried_crossing_9_03
set_option autoImplicit true
set_option linter.style.header false
open FriedCrossing
open Filter Topology Matrix
open FriedCrossing.OrderCount
variable {K : Type*} [Field K] {V₁ V₂ V₃ : Type*}
  [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
  [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
  [AddCommGroup V₃] [Module K V₃]
theorem solution : zetaOrder ![0, 1, 1, 1, 0] = -1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
