-- Prove2me | Theorems.hex_2e.hex_7f.Thm_GlobalTheory_T_integral_double_series_interchange
-- name    : GlobalTheory.T.integral_double_series_interchange
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:26:59.171803+00:00
-- url     : https://prove2.me/theorems/2e7f62d9-b811-4ef5-b38b-cd8ef7fc127d
-- title:
--   T: integral double series interchange
-- statement:
--   The T construction uses the integral double series interchange property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralDoubleSeriesInterchangeStatement.lean#L6-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralDoubleSeriesInterchangeStatement.lean#L6-L11

import Mathlib
import Definitions.hex_43.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDoubleSeriesInterchange
import Mathlib
import Definitions.hex_11.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDoubleSeriesInterchangeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.integral_double_series_interchange : ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) (𝓕 : Set X), μ 𝓕 ≠ ⊤ → ∀ (ι κ : Type) [Countable ι] [Countable κ]
    (Φ : ι → κ → X → ℂ), (∀ i k, Measurable (Φ i k)) → ∀ C : ℝ,
    (∀ u, Summable (fun p : ι × κ => ‖Φ p.1 p.2 u‖) ∧ ∑' p : ι × κ, ‖Φ p.1 p.2 u‖ ≤ C) →
    (∫ u in 𝓕, ∑' p : ι × κ, Φ p.1 p.2 u ∂μ = ∑' i, ∫ u in 𝓕, ∑' k, Φ i k u ∂μ) ∧
      Summable (fun i => ‖∫ u in 𝓕, ∑' k, Φ i k u ∂μ‖) := by sorry
