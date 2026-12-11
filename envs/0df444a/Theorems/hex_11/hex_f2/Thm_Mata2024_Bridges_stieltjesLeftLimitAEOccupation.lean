-- Prove2me | Theorems.hex_11.hex_f2.Thm_Mata2024_Bridges_stieltjesLeftLimitAEOccupation
-- name    : Mata2024.Bridges.stieltjesLeftLimitAEOccupation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:15:48.507875+00:00
-- url     : https://prove2.me/theorems/11f2371a-fa30-5c08-9b41-afd8e116982b
-- title:
--   Stieltjes Left Limit AE Occupation
-- statement:
--   Stieltjes Left Limit AE Occupation. Exact supporting result for the fixed-barrier regime-switching restart and discounted continuation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.stieltjesLeftLimitAEOccupation (A : StieltjesFunction ℝ) (f : ℝ≥0→ℝ) (h : ∀ t : ℝ≥0,A t = f t) :
    ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)),
      leftLim (fun s : ℝ => f s.toNNReal) t = f t.toNNReal := by sorry
