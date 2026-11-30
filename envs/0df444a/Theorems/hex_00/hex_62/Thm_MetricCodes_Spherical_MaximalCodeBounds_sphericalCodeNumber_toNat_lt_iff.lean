-- Prove2me | Theorems.hex_00.hex_62.Thm_MetricCodes_Spherical_MaximalCodeBounds_sphericalCodeNumber_toNat_lt_iff
-- name    : MetricCodes.Spherical.MaximalCodeBounds.sphericalCodeNumber_toNat_lt_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:55:39.191578+00:00
-- url     : https://prove2.me/theorems/006274f6-d315-455c-a479-6083a2f8ad05
-- title:
--   MetricCodes.Spherical.MaximalCodeBounds.sphericalCodeNumber_toNat_lt_iff
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | MetricCodes | external Lean 4.33.1 validation; bundle SHA256 71efd718b78c759bacc3930a694e994b71f3298c205f9195221b6370cac788b3

import Definitions.hex_6a.hex_34.Def_SpherePacking
import Definitions.hex_f4.hex_9b.Def_MetricCodes
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option autoImplicit false
open MetricCodes
open MetricCodes.Spherical
noncomputable section
open Filter Topology
open MetricCodes.Spherical.MaximalCodeBounds

theorem MetricCodes.Spherical.MaximalCodeBounds.sphericalCodeNumber_toNat_lt_iff
    {n : ℕ} {s B : ℝ} (hs : s < 1) :
    ((SpherePacking.sphericalCodeNumber n s).toNat : ℝ) < B ↔
      ∀ C : SpherePacking.SphericalCode n s, (C.points.card : ℝ) < B := by sorry
