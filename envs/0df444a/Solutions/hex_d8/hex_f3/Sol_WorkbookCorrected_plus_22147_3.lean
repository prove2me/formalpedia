-- Prove2me | solution 3 for WorkbookCorrected.plus_22147
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:41.090126+00:00
-- url     : https://prove2.me/submissions/213259ad-21de-46b8-a63e-6e89aa323f76

import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
theorem solution : Real.logb 25 10 = Real.log 10 / Real.log 25 := by
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; try ring; try abel)
  | (field_simp; ring)
  | (ext; simp)
  | grind
  | aesop
