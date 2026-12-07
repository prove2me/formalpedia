-- Prove2me | solution 2 for mem_numericalRange
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:01:02.230344+00:00
-- url     : https://prove2.me/submissions/4f548f0a-925d-4379-b802-a9a2952c149a

import Mathlib.Analysis.InnerProductSpace.Basic
import Definitions.hex_ff.hex_93.Def_Operator_NumericalRange_Basic
set_option autoImplicit false
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
theorem solution (A : E →L[ℂ] E) (z : ℂ) :
    z ∈ numericalRange A ↔ ∃ x : E, ‖x‖ = 1 ∧ ⟪x, A x⟫_ℂ = z := by 
  first | exact Iff.rfl | rfl | simp
