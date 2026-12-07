-- Prove2me | solution 2 for WorkbookCorrected.plus_29299
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:32:37.352283+00:00
-- url     : https://prove2.me/submissions/02c3e710-a663-4e78-a41a-b2f82a0aacca

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum
theorem solution : (Nat.factorial 8) + (Nat.factorial 9) + (Nat.factorial 10) = 4032000 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
