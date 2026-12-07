-- Prove2me | solution 4 for WorkbookCorrected.plus_31403
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:04:24.028486+00:00
-- url     : https://prove2.me/submissions/5331422d-22bc-4e5d-9740-f9219ef42694

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
theorem solution : (Nat.choose 32 5) - ((Nat.choose 6 1) * (Nat.choose 22 5)) + ((Nat.choose 6 2) * (Nat.choose 12 5)) = 55252 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
