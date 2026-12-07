-- Prove2me | solution 3 for opensOf_bot
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:23:00.277826+00:00
-- url     : https://prove2.me/submissions/b0fa7638-f8fb-455b-aafd-75d994e9e859

import Definitions.hex_38.hex_5f.Def_CARDB
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Definitions.hex_f6.hex_2c.Def_CARDB_Asymptotics
set_option autoImplicit true
open Set TopologicalSpace
variable {α : Type*} [Fintype α] [DecidableEq α]
theorem solution : opensOf (⊥ : TopologicalSpace α) = univ := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | simp
