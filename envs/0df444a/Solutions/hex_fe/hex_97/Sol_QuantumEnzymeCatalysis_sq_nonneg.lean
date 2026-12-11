-- Prove2me | solution 1 for QuantumEnzymeCatalysis.sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T10:56:58.631733+00:00
-- url     : https://prove2.me/submissions/9aaa8125-c26d-4d64-9af5-b3fd0d360bb5

import Mathlib.Tactic
theorem solution (x : Int) : 0 ≤ x * x := by nlinarith [sq_nonneg x]
