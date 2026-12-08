-- Prove2me | solution 2 for WorkbookSource.problem_40557
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:03.864462+00:00
-- url     : https://prove2.me/submissions/39bf36c9-8cee-4d51-a2ff-a95cde914fe9

import Mathlib
open Real Nat
theorem solution (x y : ℝ) : (2*x+6+2*y=0 ∧ 4*y+2+2*x=0) ↔ (x = -5 ∧ y = 2) := by
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> try omega <;> try linarith <;> try grind)
  | grind
  | aesop
