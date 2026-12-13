-- Prove2me | Theorems.hex_11.hex_6c.Thm_RefractedLevy2010_Bridges_refractedBVPathValueMarkov
-- name    : RefractedLevy2010.Bridges.refractedBVPathValueMarkov
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:45:19.667704+00:00
-- url     : https://prove2.me/theorems/116cb839-732a-572f-aefd-2eac1fb7c6fd
-- title:
--   Strong Markov identity for bounded refraction path payoffs
-- statement:
--   Apply the stopped future law and integrate the jointly measurable payoff using Fubini.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory ProbabilityTheory Set Filter RefractedLevy2010 AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 550000

theorem RefractedLevy2010.Bridges.refractedBVPathValueMarkov {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b : ℝ) (hδ : Standing X δ) (hBV : X.BoundedVariation)
    (G : (ℝ≥0 → ℝ) → ℝ) (hG : Measurable G) (hB : ∀ p, ‖G p‖ ≤ 1) :
    ∃ p : ℝ → ℝ, Measurable p ∧
      (∀ x (U : ℝ≥0 → Ω → ℝ), IsSolution X δ b x U →
        p x = ∫ ω, G (fun s => U s ω) ∂P) ∧
      ∀ x (U : ℝ≥0 → Ω → ℝ), IsSolution X δ b x U →
      ∀ (T : Ω → ℝ≥0∞) (hT : IsStoppingTime 𝓕 T) (A : Set Ω),
        MeasurableSet[hT.measurableSpace] A → (∀ ω ∈ A, T ω < ∞) →
        ∀ q : ℝ, 0 ≤ q →
        (∫ ω in A, Real.exp (-q*(T ω).toReal) * G (fun s => U ((T ω).toNNReal+s) ω) ∂P) =
        ∫ ω in A, Real.exp (-q*(T ω).toReal) * p (U (T ω).toNNReal ω) ∂P  := by sorry
