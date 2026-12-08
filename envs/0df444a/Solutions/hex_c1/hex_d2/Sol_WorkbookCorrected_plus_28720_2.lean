-- Prove2me | solution 2 for WorkbookCorrected.plus_28720
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T01:32:07.37245+00:00
-- url     : https://prove2.me/submissions/64fc0911-38f2-4ff0-9573-8cff77eda4c2

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum
theorem solution : (Nat.factorial 11) / ((Nat.factorial 7) * (Nat.factorial 4)) + (Nat.factorial 9) / ((Nat.factorial 5) * (Nat.factorial 4)) + (Nat.factorial 7) / ((Nat.factorial 3) * (Nat.factorial 4)) + (Nat.factorial 5) / ((Nat.factorial 1) * (Nat.factorial 4)) = 496 := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
