-- Prove2me | Theorems.hex_34.hex_63.Thm_Mata2024_Bridges_concaveLeftChordAtContinuousRightSlope
-- name    : Mata2024.Bridges.concaveLeftChordAtContinuousRightSlope
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:15:17.623773+00:00
-- url     : https://prove2.me/theorems/3463d1ca-d0e2-5bc5-8348-e66b064bc13a
-- title:
--   ConcaveLeftChordAtContinuousRightSlope
-- statement:
--   Exact checked support for the starting-reserve derivative in Lemma 3.3.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.concaveLeftChordAtContinuousRightSlope (w : ℝ→ℝ) (C : ℝ) (hC : ConcaveOn ℝ (Ici 0) w)
    (hB : ∀ x ≥ 0, ∀ y ≥ x, 0≤w y-w x ∧ w y-w x≤C*(y-x))
    (x : ℝ) (hx : 0<x) (hS : ContinuousAt (fun y => rightSlope w (max 0 y)) x) :
    Tendsto (fun ε : ℝ => (w x-w (x-ε))/ε) (𝓝[>]0) (𝓝 (rightSlope w x)) ∧
      leftSlope w x=rightSlope w x := by sorry
