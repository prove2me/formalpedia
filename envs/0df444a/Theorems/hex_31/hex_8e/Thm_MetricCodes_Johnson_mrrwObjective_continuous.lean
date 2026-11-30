-- Prove2me | Theorems.hex_31.hex_8e.Thm_MetricCodes_Johnson_mrrwObjective_continuous
-- name    : MetricCodes.Johnson.mrrwObjective_continuous
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:55:24.606098+00:00
-- url     : https://prove2.me/theorems/318e4585-db63-4620-b2bd-e17c85c6c9ff
-- title:
--   MetricCodes.Johnson.mrrwObjective_continuous
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | MetricCodes | external Lean 4.33.1 validation; bundle SHA256 71efd718b78c759bacc3930a694e994b71f3298c205f9195221b6370cac788b3

import Definitions.hex_6a.hex_34.Def_SpherePacking
import Definitions.hex_f4.hex_9b.Def_MetricCodes
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
open MetricCodes
open MetricCodes.Johnson
noncomputable section
open scoped BigOperators InnerProductSpace Matrix

theorem MetricCodes.Johnson.mrrwObjective_continuous (δ : ℝ) :
    Continuous (mrrwObjective δ) := by sorry
