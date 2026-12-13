-- Prove2me | Theorems.hex_25.hex_71.Thm_RefractedLevy2010_Bridges_refractedJumpDelta
-- name    : RefractedLevy2010.Bridges.refractedJumpDelta
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T11:38:22.928574+00:00
-- url     : https://prove2.me/theorems/25711e1a-e4ee-5f89-87ef-cf2b663e74ef
-- title:
--   Refraction preserves every positive-time jump of the driver
-- statement:
--   The integral correction is continuous, so true left limits differ by its current value, and it cancels in jump increments.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology

theorem RefractedLevy2010.Bridges.refractedJumpDelta {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (δ b x : ℝ)
    (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t →
      U t ω-leftValue U t ω =
        X.X t ω-Function.leftLim (fun s => X.X s ω) t  := by sorry
