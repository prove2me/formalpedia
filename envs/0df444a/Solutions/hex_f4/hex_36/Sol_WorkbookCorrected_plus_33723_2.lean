-- Prove2me | solution 2 for WorkbookCorrected.plus_33723
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:45:26.701936+00:00
-- url     : https://prove2.me/submissions/bbd9428e-0b96-490a-938d-41dfe1b672aa

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum
theorem solution : (Nat.choose 100 50) = (Nat.factorial 100) / ((Nat.factorial 50) * (Nat.factorial 50)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
