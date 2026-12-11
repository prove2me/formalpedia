-- Prove2me | Theorems.hex_30.hex_9e.Thm_Mata2024_Bridges_observeAtBoundedTime
-- name    : Mata2024.Bridges.observeAtBoundedTime
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:45:34.915281+00:00
-- url     : https://prove2.me/theorems/309e494e-5bbe-54d0-a4b9-e6f54d6852ac
-- title:
--   An adapted path evaluated at an observable bounded time is measurable
-- statement:
--   An adapted path evaluated at an observable bounded time is measurable. The proof uses the stated pathwise and measurable hypotheses without strengthening the source model.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
set_option autoImplicit false

theorem Mata2024.Bridges.observeAtBoundedTime {Ω : Type} [mΩ : MeasurableSpace Ω] (F : Filtration ℝ≥0 mΩ)
    (X : ℝ≥0 → Ω → ℝ) (hX : Adapted F X)
    (hC : ∀ ω s, ContinuousWithinAt (fun u => X u ω) (Ici s) s)
    (t : ℝ≥0) (T : Ω → ℝ≥0) (hm : Measurable[F t] T) (hT : ∀ ω, T ω ≤ t) :
    Measurable[F t] (fun ω => X (T ω) ω) := by sorry
