-- Prove2me | solution 2 for WorkbookSource.problem_48161
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:28.187507+00:00
-- url     : https://prove2.me/submissions/79d97cad-0b2c-4608-bbca-3e7739a4210a

import Mathlib
open Real Nat
theorem solution (x y z t : ℝ) : x - y + z - t = 1 ∧ 8 * x - 4 * y + 2 * z - t = 16 ∧ 27 * x - 9 * y + 3 * z - t = 81 ∧ 64 * x - 16 * y + 4 * z - t = 256 ↔ x = 10 ∧ y = 35 ∧ z = 50 ∧ t = 24 := by
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> try omega <;> try linarith <;> try grind)
  | grind
  | aesop
