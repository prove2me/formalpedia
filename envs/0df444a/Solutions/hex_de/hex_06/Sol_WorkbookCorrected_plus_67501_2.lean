-- Prove2me | solution 2 for WorkbookCorrected.plus_67501
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:05:42.013113+00:00
-- url     : https://prove2.me/submissions/7d8c7059-37a2-485e-9953-2098f43f2e20

import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.NormNum
theorem solution : ((3 : ℕ) + 3) ^ 3 = 3 ^ 3 * 3 ^ 0 + 3 * (3 ^ 2 * 3 ^ 1) + 3 * (3 ^ 1 * 3 ^ 2) + 3 ^ 0 * 3 ^ 3 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
