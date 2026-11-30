-- Prove2me | Theorems.hex_26.hex_bb.Thm_GlobalTheory_measurable_iteratedDeriv_of_differentiableOn
-- name    : GlobalTheory.measurable_iteratedDeriv_of_differentiableOn
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:33:28.361553+00:00
-- url     : https://prove2.me/theorems/26bbd1df-ff60-4727-a2b6-3d8bed6bbdff
-- title:
--   Global Theory: measurable iterated Deriv of differentiable On
-- statement:
--   The Global Theory construction uses the measurable iterated Deriv of differentiable On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasurableMeromorphicContinuation.lean#L6-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasurableMeromorphicContinuation.lean#L6-L47

import Mathlib
import Definitions.hex_10.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableMeromorphicContinuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open GlobalTheory

theorem GlobalTheory.measurable_iteratedDeriv_of_differentiableOn {X : Type} [MeasurableSpace X]
    (F : ℂ → X → ℂ) (V : Set ℂ) (hV : IsOpen V)
    (hdiff : ∀ g, DifferentiableOn ℂ (F · g) V) (hmeas : ∀ s ∈ V, Measurable (F s)) (n : ℕ) :
    (∀ g, DifferentiableOn ℂ (iteratedDeriv n (F · g)) V) ∧
      ∀ s ∈ V, Measurable (fun g => iteratedDeriv n (F · g) s) := by sorry
