-- Prove2me | solution 2 for lean_workbook_plus_2284_repaired
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:09:17.76581+00:00
-- url     : https://prove2.me/submissions/e8512a94-cde2-432a-85a6-6b1cb66062eb

import Mathlib.Analysis.Complex.Basic
theorem solution (f : ℝ → ℝ) (x : ℝ) (hf : f x = 0) (hx : x = 0) : f x = 0 ↔ x = 0 := by
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> try omega <;> try linarith <;> try grind)
  | grind
  | aesop
