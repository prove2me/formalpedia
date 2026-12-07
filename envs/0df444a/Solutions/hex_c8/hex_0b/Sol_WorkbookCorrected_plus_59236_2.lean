-- Prove2me | solution 2 for WorkbookCorrected.plus_59236
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:09:01.049607+00:00
-- url     : https://prove2.me/submissions/fa2340c5-5012-48b7-9f8b-7cf59fb2f905

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
theorem solution : Nat.choose 4 2 = 6 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
