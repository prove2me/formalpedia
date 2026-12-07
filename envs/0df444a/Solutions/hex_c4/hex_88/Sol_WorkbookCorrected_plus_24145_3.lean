-- Prove2me | solution 3 for WorkbookCorrected.plus_24145
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:29:05.334576+00:00
-- url     : https://prove2.me/submissions/f79b2e29-fa0c-4941-99d9-4e0af7c19b85

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum
theorem solution : (Nat.factorial 7)/((Nat.factorial 2)*(Nat.factorial 2)) = 1260 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
