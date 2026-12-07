-- Prove2me | solution 2 for WorkbookCorrected.plus_65405
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:54:07.727063+00:00
-- url     : https://prove2.me/submissions/8a6c3592-17c4-4e18-b551-0e689393fafd

import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.NormNum
theorem solution : (8 : ℕ) ^ 2 * 10 ^ 8 = 6400000000 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
