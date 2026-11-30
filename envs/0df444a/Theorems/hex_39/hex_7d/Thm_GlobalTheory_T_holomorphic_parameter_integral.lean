-- Prove2me | Theorems.hex_39.hex_7d.Thm_GlobalTheory_T_holomorphic_parameter_integral
-- name    : GlobalTheory.T.holomorphic_parameter_integral
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:26:33.300647+00:00
-- url     : https://prove2.me/theorems/397d886c-88d1-47bc-8ddc-aa0bd6a7b5cf
-- title:
--   T: holomorphic parameter integral
-- statement:
--   The T construction uses the holomorphic parameter integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicParameterIntegralStatement.lean#L6-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicParameterIntegralStatement.lean#L6-L10

import Mathlib
import Definitions.hex_69.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicParameterIntegral
import Mathlib
import Definitions.hex_f8.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicParameterIntegralStatement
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

theorem GlobalTheory.T.holomorphic_parameter_integral : ∀ {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (μK : Measure α) [IsFiniteMeasure μK] (μ : Measure β) [SFinite μ]
    (A : α → β → ℂ) (a : β → ℝ), Measurable a → (∀ l, 0 < a l) → AEStronglyMeasurable (Function.uncurry A) (μK.prod μ) →
    ∀ g : β → ℝ, (∀ s : ℝ, 1 < s → Integrable (fun l => g l * a l ^ s) μ) → (∀ k l, ‖A k l‖ ≤ g l) →
    DifferentiableOn ℂ (fun z : ℂ => ∫ k, ∫ l, A k l * ((a l : ℝ) : ℂ) ^ z ∂μ ∂μK) {z : ℂ | 1 < z.re} := by sorry
