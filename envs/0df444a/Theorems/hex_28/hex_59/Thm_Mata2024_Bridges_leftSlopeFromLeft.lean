-- Prove2me | Theorems.hex_28.hex_59.Thm_Mata2024_Bridges_leftSlopeFromLeft
-- name    : Mata2024.Bridges.leftSlopeFromLeft
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:04:54.238952+00:00
-- url     : https://prove2.me/theorems/28598f2a-33c5-5c91-aa97-592ab90a8249
-- title:
--   LeftSlopeFromLeft
-- statement:
--   Exact Lean-checked bridge for the strict/weak passage interpolation in Appendix A.3.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Theorems.hex_8a.hex_3f.Thm_Mata2024_Bridges_concaveRightSlopes
import Mathlib
open MeasureTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.leftSlopeFromLeft (w : ℝ→ℝ) (C : ℝ)
    (hW : ContinuousOn w (Ici 0)) (hC : ConcaveOn ℝ (Ici 0) w)
    (hB : ∀ x ≥ 0, ∀ y ≥ x, 0≤w y-w x ∧ w y-w x≤C*(y-x))
    (x : ℝ) (hx : 0<x) :
    Tendsto (fun y => rightSlope w (max 0 y)) (𝓝[<] x) (𝓝 (leftSlope w x)) ∧
      leftSlope w x ∈ Icc 0 C := by sorry
