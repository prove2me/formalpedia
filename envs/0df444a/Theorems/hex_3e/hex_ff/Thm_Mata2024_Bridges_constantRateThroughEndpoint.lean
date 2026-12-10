-- Prove2me | Theorems.hex_3e.hex_ff.Thm_Mata2024_Bridges_constantRateThroughEndpoint
-- name    : Mata2024.Bridges.constantRateThroughEndpoint
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:33:42.772488+00:00
-- url     : https://prove2.me/theorems/3eff5b70-a5fe-5f20-a7cb-37da47f9039a
-- title:
--   Constant Rate Through Endpoint
-- statement:
--   Constant Rate Through Endpoint. Exact supporting result for the fixed-barrier regime-switching restart and discounted continuation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory Set Filter
set_option autoImplicit false

theorem Mata2024.Bridges.constantRateThroughEndpoint (q : ℝ → ℝ) (r T : ℝ) (hT : 0 ≤ T)
    (hq : ∀ s ∈ Ico (0:ℝ) T, q s = r) :
    (∫ s in (0:ℝ)..T,q s) = r*T := by sorry
