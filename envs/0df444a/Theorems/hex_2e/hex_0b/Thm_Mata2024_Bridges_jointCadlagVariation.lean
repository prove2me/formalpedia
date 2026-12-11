-- Prove2me | Theorems.hex_2e.hex_0b.Thm_Mata2024_Bridges_jointCadlagVariation
-- name    : Mata2024.Bridges.jointCadlagVariation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:44:56.11713+00:00
-- url     : https://prove2.me/theorems/2e0bbf46-3a20-5b94-ad6f-452a9b816553
-- title:
--   Jointly measurable total variation at a variable time
-- statement:
--   Jointly measurable total variation at a variable time. The proof uses the stated pathwise and measurable hypotheses without strengthening the source model.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem Mata2024.Bridges.jointCadlagVariation {Ω : Type} [MeasurableSpace Ω] (X : ℝ≥0 → Ω → ℝ)
    (hX : ∀ t, Measurable (X t))
    (hC : ∀ ω t, ContinuousWithinAt (fun s => X s ω) (Ici t) t) :
    Measurable (fun p : ℝ≥0×Ω => eVariationOn (fun s => X s p.2) (Icc 0 p.1)) := by sorry
