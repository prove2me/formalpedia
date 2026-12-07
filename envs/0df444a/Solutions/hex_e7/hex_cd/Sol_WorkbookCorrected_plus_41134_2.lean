-- Prove2me | solution 2 for WorkbookCorrected.plus_41134
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:15:24.328304+00:00
-- url     : https://prove2.me/submissions/7f156d65-b35a-461c-9fb6-5b99b07782c5

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
theorem solution : (Nat.choose 11 5) - (Nat.choose 5 3) = 452 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
