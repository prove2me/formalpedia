-- Prove2me | solution 2 for WorkbookSource.problem_13737
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:25.474655+00:00
-- url     : https://prove2.me/submissions/2a3c5d5c-468f-4ec0-a875-5dcc7b0f1cf0

import Mathlib
open Real Nat
theorem solution (x1 x2 x3 x4 x5 : ℝ) : x1 + x2 + x3 = 3 ∧ x2 + x3 + x4 = 3 ∧ x3 + x4 + x5 = 3 ∧ x4 + x5 + x1 = 3 ∧ x5 + x1 + x2 = 3 ↔ x1 = 1 ∧ x2 = 1 ∧ x3 = 1 ∧ x4 = 1 ∧ x5 = 1 := by
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> try omega <;> try linarith <;> try grind)
  | grind
  | aesop
