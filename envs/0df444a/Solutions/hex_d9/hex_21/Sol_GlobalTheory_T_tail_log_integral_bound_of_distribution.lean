-- Prove2me | solution 1 for GlobalTheory.T.tail_log_integral_bound_of_distribution
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T22:09:44.807393+00:00
-- url     : https://prove2.me/submissions/6aff1734-3f84-4957-91cc-b9384b259fe6

import Mathlib
import Definitions.hex_e6.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TailLogIntegralBoundOfDistribution
import Definitions.hex_cf.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TailLogIntegralBoundOfDistributionStatement
import Theorems.hex_46.hex_ff.Thm_GlobalTheory_lintegral_log_le_of_tail_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexOrder Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (X : Type) [MeasurableSpace X] (μ : MeasureTheory.Measure X) (r : X → ℝ) (D : ℕ) (C R : ℝ), Measurable r → 0 ≤ C → Real.exp 1 ≤ R → (∀ ρ, R ≤ ρ → μ {x | ρ ≤ r x} ≤ ENNReal.ofReal (C * Real.log ρ ^ D / ρ)) → ∫⁻ x in {x | R ≤ r x}, ENNReal.ofReal (Real.log (r x)) ∂μ ≤ ENNReal.ofReal (C * (∑' k : ℕ, ((k : ℝ) + 2) ^ (D + 1) / 2 ^ k) * Real.log R ^ (D + 1) / R) := by
  first | exact @GlobalTheory.lintegral_log_le_of_tail_bound | exact GlobalTheory.lintegral_log_le_of_tail_bound | (intros; apply GlobalTheory.lintegral_log_le_of_tail_bound <;> assumption)
end _root_.GlobalTheory.T
