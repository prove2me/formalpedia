-- Prove2me | solution 2 for WorkbookCorrected.plus_6006
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:17:24.983433+00:00
-- url     : https://prove2.me/submissions/92560f47-0e4c-4b6b-beb2-c89ff0e5f31a

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
theorem solution : (Nat.choose 9 2) * 11 = (Nat.choose 12 2) * 6 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
