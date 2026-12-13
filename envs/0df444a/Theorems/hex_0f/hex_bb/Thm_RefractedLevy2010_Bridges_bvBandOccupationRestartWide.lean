-- Prove2me | Theorems.hex_0f.hex_bb.Thm_RefractedLevy2010_Bridges_bvBandOccupationRestartWide
-- name    : RefractedLevy2010.Bridges.bvBandOccupationRestartWide
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:56:35.865771+00:00
-- url     : https://prove2.me/theorems/0fbb23de-50ce-554b-b688-021ca04aff6f
-- title:
--   Band occupation restart includes finite ties with zero remainder
-- statement:
--   The shifted band clock is zero on a finite tie, so the same restart integral is valid over the enlarged stopping event.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 800000

theorem RefractedLevy2010.Bridges.bvBandOccupationRestartWide {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] (X : SpectrallyNegativeLevy P 𝓕)
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ b q a l : ℝ) (hδ : Standing X δ) (hBV : X.BoundedVariation) (hq : 0 < q)
    (B : Set ℝ) (hB : MeasurableSet B) :
    ∃ p : ℝ → ℝ, Measurable p ∧ (∀ x, 0 ≤ p x) ∧
      (∀ x (U : ℝ≥0 → Ω → ℝ), IsSolution X δ b x U →
        occupation P U q (fun ω => min (lower U l ω) (upper U a ω)) B = ENNReal.ofReal (p x)) ∧
      ∀ x (U : ℝ≥0 → Ω → ℝ), IsSolution X δ b x U →
      ∀ (T : Ω → ℝ≥0∞) (hT : IsStoppingTime 𝓕 T) (A : Set Ω),
        MeasurableSet[hT.measurableSpace] A →
        (∀ ω, T ω < min (lower U l ω) (upper U a ω) → ω ∈ A) →
        (∀ ω ∈ A, T ω ≤ min (lower U l ω) (upper U a ω) ∧ T ω < ⊤) →
        let K := fun ω => min (lower U l ω) (upper U a ω)
        occupation P U q K B = occupation P U q (fun ω => min (T ω) (K ω)) B +
          ENNReal.ofReal (∫ ω in A, Real.exp (-q*(T ω).toReal)*p (U (T ω).toNNReal ω) ∂P)  := by sorry
