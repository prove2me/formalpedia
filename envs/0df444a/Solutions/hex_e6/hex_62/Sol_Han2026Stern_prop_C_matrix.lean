-- Prove2me | solution 1 for Han2026Stern.prop_C_matrix
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T08:42:37.113904+00:00
-- url     : https://prove2.me/submissions/6660fbbc-9a4f-48e7-b2e8-2fb7bc224274

import Mathlib
import Definitions.hex_84.hex_07.Def_Han2026Stern_Defs
set_option autoImplicit false

set_option autoImplicit false

open Han2026Stern Polynomial

namespace Han2026Stern

theorem prop_C_matrix_arch :
    let ρ : (ZMod 2)[X] := 1 + X + X ^ 2
    let M : Matrix (Fin 2) (Fin 2) (ZMod 2)[X] :=
      !![1 + X, X ^ 2; 1, 0] * !![1 + X, X ^ 3; 1, 0] * !![ρ, X ^ 3; 1, 0]
    M.trace = ρ ∧ M.det = X ^ 8 := by
  intro ρ M
  have h2 : (2 : (ZMod 2)[X]) = 0 := by
    simpa using CharP.cast_eq_zero (ZMod 2)[X] 2
  simp only [M, ρ, Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  constructor
  · linear_combination (X + 2 * X ^ 2 + 3 * X ^ 3 + 2 * X ^ 4) * h2
  · linear_combination (-X ^ 8) * h2


end Han2026Stern

open Polynomial

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Han2026Stern in
theorem solution :
    let ρ : (ZMod 2)[X] := 1 + X + X ^ 2
    let M : Matrix (Fin 2) (Fin 2) (ZMod 2)[X] :=
      !![1 + X, X ^ 2; 1, 0] * !![1 + X, X ^ 3; 1, 0] * !![ρ, X ^ 3; 1, 0]
    M.trace = ρ ∧ M.det = X ^ 8 := by
  apply Han2026Stern.prop_C_matrix_arch <;> assumption
