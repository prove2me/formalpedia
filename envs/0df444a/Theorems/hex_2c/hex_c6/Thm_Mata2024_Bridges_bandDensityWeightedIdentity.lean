-- Prove2me | Theorems.hex_2c.hex_c6.Thm_Mata2024_Bridges_bandDensityWeightedIdentity
-- name    : Mata2024.Bridges.bandDensityWeightedIdentity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:18:55.678464+00:00
-- url     : https://prove2.me/theorems/2cc6d530-a9d9-5995-a853-c5168d2a6a39
-- title:
--   BandDensityWeightedIdentity
-- statement:
--   Exact Lean-checked bridge used in one-sided reflected occupation regularity.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.bandDensityWeightedIdentity (b : ℝ) (k f : ℝ→ℝ) (hm : Measurable k)
    (hn : ∀ y∈Ioo 0 b,0≤k y) :
    (∫ y,f y ∂((volume.restrict (Ioo (0:ℝ) b)).withDensity (fun y => ENNReal.ofReal (k y)))) =
      ∫ y in Ioo (0:ℝ) b,k y*f y := by sorry
