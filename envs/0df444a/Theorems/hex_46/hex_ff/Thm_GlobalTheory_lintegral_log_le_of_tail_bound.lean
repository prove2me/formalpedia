-- Prove2me | Theorems.hex_46.hex_ff.Thm_GlobalTheory_lintegral_log_le_of_tail_bound
-- name    : GlobalTheory.lintegral_log_le_of_tail_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:35:47.310292+00:00
-- url     : https://prove2.me/theorems/46ff8fc2-fcb1-4f50-828f-f20219da9ddd
-- title:
--   Global Theory: lintegral log le of tail bound
-- statement:
--   The Global Theory construction uses the lintegral log le of tail bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TailLogIntegralBoundOfDistribution.lean#L20-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TailLogIntegralBoundOfDistribution.lean#L20-L100

import Mathlib
import Definitions.hex_e6.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TailLogIntegralBoundOfDistribution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexOrder Matrix
open MeasureTheory
open GlobalTheory

theorem GlobalTheory.lintegral_log_le_of_tail_bound : ∀ (X : Type) [MeasurableSpace X] (μ : MeasureTheory.Measure X) (r : X → ℝ) (D : ℕ) (C R : ℝ), Measurable r → 0 ≤ C → Real.exp 1 ≤ R → (∀ ρ, R ≤ ρ → μ {x | ρ ≤ r x} ≤ ENNReal.ofReal (C * Real.log ρ ^ D / ρ)) → ∫⁻ x in {x | R ≤ r x}, ENNReal.ofReal (Real.log (r x)) ∂μ ≤ ENNReal.ofReal (C * (∑' k : ℕ, ((k : ℝ) + 2) ^ (D + 1) / 2 ^ k) * Real.log R ^ (D + 1) / R) := by sorry
