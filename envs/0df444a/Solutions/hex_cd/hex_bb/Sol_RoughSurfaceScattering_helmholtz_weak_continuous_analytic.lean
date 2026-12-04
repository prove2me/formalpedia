-- Prove2me | solution 1 for RoughSurfaceScattering.helmholtz_weak_continuous_analytic
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T05:02:09.517579+00:00
-- url     : https://prove2.me/submissions/ae8f274e-d3a5-4a69-9ff0-38890cc87031
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_57.hex_f0.Thm_RoughSurfaceScattering_helmholtz_weak_continuous_regular
import Theorems.hex_78.hex_a6.Thm_RoughSurfaceScattering_helmholtz_analytic

open MeasureTheory Filter Topology
open RoughSurfaceScattering

theorem solution (k : ℝ) (U : Set R2) (hU : IsOpen U) (u : R2 → ℂ)
    (hc : ContinuousOn u U)
    (hw : ∀ φ : R2 → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x, u x * (Laplacian.laplacian φ x + ((k : ℂ) ^ 2) * φ x) = 0) :
    AnalyticOnNhd ℝ u U := by
  obtain ⟨h2, hH⟩ := helmholtz_weak_continuous_regular k U hU u hc hw
  exact helmholtz_analytic k U hU u h2 hH
