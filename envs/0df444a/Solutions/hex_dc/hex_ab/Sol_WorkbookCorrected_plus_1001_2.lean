-- Prove2me | solution 2 for WorkbookCorrected.plus_1001
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:22:47.570568+00:00
-- url     : https://prove2.me/submissions/ca868076-3942-402b-b716-ad7b9279161e

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
theorem solution : Nat.choose 11 5 - Nat.choose 5 2 * Nat.choose 6 3 = 262 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
