-- Prove2me | solution 2 for WorkbookCorrected.plus_21879
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:22:09.011658+00:00
-- url     : https://prove2.me/submissions/acbb791f-0e81-42b7-8a36-f0f86a39103d

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
theorem solution : ( (Nat.choose 6 4) + (Nat.choose 5 4) + 11*((Nat.choose 6 3) + (Nat.choose 5 3)) + 30*((Nat.choose 6 2) + (Nat.choose 5 2)) ) = 1100 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
