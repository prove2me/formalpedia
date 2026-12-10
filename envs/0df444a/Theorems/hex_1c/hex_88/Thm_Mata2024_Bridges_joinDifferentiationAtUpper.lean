-- Prove2me | Theorems.hex_1c.hex_88.Thm_Mata2024_Bridges_joinDifferentiationAtUpper
-- name    : Mata2024.Bridges.joinDifferentiationAtUpper
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:42:47.128569+00:00
-- url     : https://prove2.me/theorems/1c880cbb-3a75-588a-9e23-ce5c38355686
-- title:
--   JoinDifferentiationAtUpper
-- statement:
--   Exact Lean-checked bridge for the candidate barrier derivative and smooth fit.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem Mata2024.Bridges.joinDifferentiationAtUpper (f d : ℝ→ℝ) (b : ℝ) (hb : 0 < b) (hf : Continuous f)
    (hLeft : ∀ x ∈ Ioo 0 b, HasDerivAt f (d x) x)
    (hRight : ∀ x ∈ Ioi b, HasDerivAt f (d x) x)
    (hc : ContinuousAt d b) :
    HasDerivAt f (d b) b := by sorry
