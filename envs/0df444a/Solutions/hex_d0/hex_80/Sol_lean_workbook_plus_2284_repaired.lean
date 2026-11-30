-- Prove2me | solution 1 for lean_workbook_plus_2284_repaired
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-30T15:17:05.879392+00:00
-- url     : https://prove2.me/submissions/a8175d7e-9832-4e0f-acec-6216ecf8af36

import Mathlib.Analysis.Complex.Basic

theorem solution (f : ℝ → ℝ) (x : ℝ) (hf : f x = 0) (hx : x = 0) : f x = 0 ↔ x = 0 := by
  constructor
  · intro _
    exact hx
  · intro _
    exact hf
