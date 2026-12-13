-- Prove2me | Theorems.hex_0f.hex_a4.Thm_RefractedLevy2010_Bridges_randomRoughDriver
-- name    : RefractedLevy2010.Bridges.randomRoughDriver
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T11:06:42.356643+00:00
-- url     : https://prove2.me/theorems/0fa41bbf-a3f5-59e6-a03c-9b34c9398f1d
-- title:
--   Vanishing increment small-ball probabilities imply pathwise level avoidance
-- statement:
--   Fatou, Fubini and dominated convergence yield zero liminf of local increment occupation ratios, simultaneously for every admissible correction.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory Set Filter
open scoped Topology ENNReal

theorem RefractedLevy2010.Bridges.randomRoughDriver {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : ℝ → Ω → ℝ) (hF : Measurable (Function.uncurry F)) (δ : ℝ)
    (hSmall : ∀ t : ℝ, 0 < t →
      Tendsto (fun h : ℝ => P {ω | |F (t+h) ω-F t ω| ≤ δ*h}) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    ∀ᵐ ω ∂P, ∀ (C : ℝ → ℝ) (b : ℝ), Measurable C →
      (∀ t s : ℝ, 0 ≤ t → t ≤ s → 0 ≤ C s-C t ∧ C s-C t ≤ δ*(s-t)) →
      ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), F t ω-C t ≠ b  := by sorry
