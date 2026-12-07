-- Prove2me | solution 2 for WorkbookCorrected.plus_43736
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:09:20.625051+00:00
-- url     : https://prove2.me/submissions/28c9bad3-4adc-43d5-be95-6ce0fb1f16fe

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
theorem solution : ((Nat.choose 12 5)) = 792 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
