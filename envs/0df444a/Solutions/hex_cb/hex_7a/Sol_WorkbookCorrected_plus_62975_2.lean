-- Prove2me | solution 2 for WorkbookCorrected.plus_62975
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:45:59.250497+00:00
-- url     : https://prove2.me/submissions/ca2977c5-7eca-4828-a746-14881a9b8101

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum
theorem solution : (Nat.choose 9 4) * ((Nat.factorial 5) / ((Nat.factorial 2) * (Nat.factorial 2))) = (Nat.factorial 9) / ((Nat.factorial 2) * (Nat.factorial 2) * (Nat.factorial 4)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
