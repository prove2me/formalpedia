-- Prove2me | solution 2 for WorkbookCorrected.plus_70458
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:57:46.49734+00:00
-- url     : https://prove2.me/submissions/d6bb9804-745b-46ab-b0cc-b42c13cfca19

import Mathlib.Data.Nat.Factorial.Basic
theorem solution : Nat.factorial 7 / (Nat.factorial 3 * Nat.factorial 3) = 140 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
