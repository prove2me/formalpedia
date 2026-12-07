-- Prove2me | solution 2 for WorkbookCorrected.plus_8968
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:30:51.306772+00:00
-- url     : https://prove2.me/submissions/af2f8097-9f09-4db4-9d75-dd6ea2c82b41

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
theorem solution : Nat.choose 3 0 + Nat.choose 4 1 + Nat.choose 5 2 = Nat.choose 6 2 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
