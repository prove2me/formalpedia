-- Prove2me | solution 2 for WorkbookCorrected.plus_50821
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:09:17.529995+00:00
-- url     : https://prove2.me/submissions/b442c26f-71c5-4921-9bd7-da06e0065e74

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
theorem solution : (Nat.choose 14 5) = 2002 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
