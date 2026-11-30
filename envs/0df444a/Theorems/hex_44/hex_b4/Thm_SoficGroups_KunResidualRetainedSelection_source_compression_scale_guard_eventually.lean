-- Prove2me | Theorems.hex_44.hex_b4.Thm_SoficGroups_KunResidualRetainedSelection_source_compression_scale_guard_eventually
-- name    : SoficGroups.KunResidualRetainedSelection.source_compression_scale_guard_eventually
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:29.358829+00:00
-- url     : https://prove2.me/theorems/44b4f3d4-2bb5-4d45-987f-96d3bbbd250c
-- title:
--   SoficGroups.KunResidualRetainedSelection.source_compression_scale_guard_eventually
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | NonSoficGroup | external Lean 4.33.1 validation; bundle SHA256 e4e7c115f408742b878c14f4769b505077b1d17e709feeb80a84df8bd512b1c7

import Mathlib
import Definitions.hex_55.hex_eb.Def_NonSoficGroup
set_option autoImplicit true
noncomputable section
open SoficGroups
open SoficGroups.KunResidualRetainedSelection
open Filter Topology
open scoped BigOperators Pointwise symmDiff

theorem SoficGroups.KunResidualRetainedSelection.source_compression_scale_guard_eventually
    (H eta : ℕ → ℝ)
    (hH : Tendsto H atTop (𝓝 0))
    (heta : Tendsto eta atTop (𝓝 0)) :
    ∀ᶠ n in atTop,
      eta n ≤ (1 : ℝ) / 2 ∧
        2 * (Real.exp (H n) - 1 + 2 * eta n) < 1 := by sorry
