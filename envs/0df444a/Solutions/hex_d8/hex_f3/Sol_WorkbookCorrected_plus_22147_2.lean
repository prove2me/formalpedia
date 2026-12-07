-- Prove2me | solution 2 for WorkbookCorrected.plus_22147
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:14:51.16587+00:00
-- url     : https://prove2.me/submissions/a899a3af-fa32-4429-9f66-22715e3542e0

import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
theorem solution : Real.logb 25 10 = Real.log 10 / Real.log 25 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
