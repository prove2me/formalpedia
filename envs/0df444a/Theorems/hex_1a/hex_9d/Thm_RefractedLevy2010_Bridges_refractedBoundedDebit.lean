-- Prove2me | Theorems.hex_1a.hex_9d.Thm_RefractedLevy2010_Bridges_refractedBoundedDebit
-- name    : RefractedLevy2010.Bridges.refractedBoundedDebit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:30:07.971482+00:00
-- url     : https://prove2.me/theorems/1a9df0ee-3242-5f81-ab6d-957f1e6f517b
-- title:
--   An actual refracted solution is a measurable adapted bounded-debit correction
-- statement:
--   Use the solved equation on a conull initial event and replace the correction by zero on its complement. The debit differences lie between zero and the maximal rate times the elapsed time.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.refractedBoundedDebit {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ b x : ℝ) (hδ : 0 ≤ δ)
    (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U) :
    ∃ C : ℝ → Ω → ℝ, Measurable (Function.uncurry C) ∧
      (∀ t : ℝ, Measurable[𝓕 t.toNNReal] (C t)) ∧
      (∀ ω t s, 0 ≤ t → t ≤ s → 0 ≤ C s ω-C t ω ∧ C s ω-C t ω ≤ δ*(s-t)) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → U t.toNNReal ω = x+X.X t.toNNReal ω-C t ω  := by sorry
