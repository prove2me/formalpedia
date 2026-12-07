-- Prove2me | solution 2 for WorkbookCorrected.plus_50991
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:12:44.982012+00:00
-- url     : https://prove2.me/submissions/99c63473-15c0-48cb-a252-cf4d1d77de4f

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum
theorem solution : (Nat.factorial 5) = 5 * 4 * 3 * 2 * 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
