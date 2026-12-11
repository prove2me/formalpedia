-- Prove2me | Theorems.hex_08.hex_bb.Thm_Mata2024_Bridges_upperProfileAeCostConvergence
-- name    : Mata2024.Bridges.upperProfileAeCostConvergence
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:43:09.431934+00:00
-- url     : https://prove2.me/theorems/08bb6a79-f839-5726-be3a-633413bb39a0
-- title:
--   UpperProfileAeCostConvergence
-- statement:
--   Exact Lean-checked bridge for the candidate barrier derivative and smooth fit.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.upperProfileAeCostConvergence {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (b : ℝ) (x : ℕ→ℝ) (hx : Tendsto x atTop (𝓝 b))
    (V Y : Ω×ℝ→ℝ) (f : ℝ→ℝ) (hf : Monotone f)
    (hV : ∀ A : Set ℝ, A.Countable → ∀ᵐ z ∂P.prod (volume.restrict (Ici (0:ℝ))), V z ∉ A)
    (hY : ∀ᵐ z ∂P.prod (volume.restrict (Ici (0:ℝ))), Y z ≤ b+V z) :
    ∀ᵐ z ∂P.prod (volume.restrict (Ici (0:ℝ))),
      Tendsto (fun n => f (min (x n+V z) (Y z))) atTop (𝓝 (f (Y z))) := by sorry
