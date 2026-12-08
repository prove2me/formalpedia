-- Prove2me | solution 3 for mem_numericalRange
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:06:19.999079+00:00
-- url     : https://prove2.me/submissions/72399ee4-9907-4fb1-a6be-ddfdeff983c8

import Mathlib.Analysis.InnerProductSpace.Basic
import Definitions.hex_ff.hex_93.Def_Operator_NumericalRange_Basic
set_option autoImplicit false
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
theorem solution (A : E →L[ℂ] E) (z : ℂ) :
    z ∈ numericalRange A ↔ ∃ x : E, ‖x‖ = 1 ∧ ⟪x, A x⟫_ℂ = z := by
  try intros
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | decide
  | simp
  | simp_all
  | omega
  | linarith
  | nlinarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
