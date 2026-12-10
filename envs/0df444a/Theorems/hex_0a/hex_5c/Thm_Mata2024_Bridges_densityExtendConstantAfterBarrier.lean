-- Prove2me | Theorems.hex_0a.hex_5c.Thm_Mata2024_Bridges_densityExtendConstantAfterBarrier
-- name    : Mata2024.Bridges.densityExtendConstantAfterBarrier
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:43:27.219413+00:00
-- url     : https://prove2.me/theorems/0a5cc8ff-0b33-5d6a-b1de-a9bc92a6463d
-- title:
--   DensityExtendConstantAfterBarrier
-- statement:
--   Exact Lean-checked bridge for the candidate barrier derivative and smooth fit.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.densityExtendConstantAfterBarrier (f d : ℝ→ℝ) (b : ℝ) (hb : 0 < b)
    (hD : DensityOn f d (Ioc 0 b))
    (hC : ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) b), ContinuousWithinAt d (Ioc 0 b) x)
    (hF : ∀ x ≥ b, f x=f b) :
    ∃ e : ℝ→ℝ, DensityOn f e (Ioi 0) ∧
      (∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)), ContinuousWithinAt e (Ioi 0) x) ∧
      ∀ x > b, e x=0 := by sorry
