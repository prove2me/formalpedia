-- Prove2me | solution 2 for WorkbookCorrected.plus_60818
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T01:35:26.228194+00:00
-- url     : https://prove2.me/submissions/8f0df083-33d5-4bac-9348-2ea5dfb30777

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum
theorem solution : (Nat.factorial 10) / ((Nat.factorial 4) * (Nat.factorial 6)) * ((Nat.factorial 6) / ((Nat.factorial 3) * (Nat.factorial 3))) * ((Nat.factorial 3) / ((Nat.factorial 2) * (Nat.factorial 1))) * ((Nat.factorial 1) / ((Nat.factorial 1) * (Nat.factorial 0))) = 12600 := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
