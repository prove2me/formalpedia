-- Prove2me | Theorems.hex_1a.hex_5a.Thm_GlobalTheory_span_twistDets_eq
-- name    : GlobalTheory.span_twistDets_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:50:31.566614+00:00
-- url     : https://prove2.me/theorems/1a5af3cf-b808-5e50-9a0f-7f56c19cfe23
-- title:
--   Global Theory: span twist Dets eq
-- statement:
--   The Global Theory construction uses the span twist Dets eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanScaledMappedRowDetsEqPowMulSpan.lean#L24-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanScaledMappedRowDetsEqPowMulSpan.lean#L24-L86

import Mathlib
import Definitions.hex_41.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointShiftSt
import Definitions.hex_a3.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Dets
import Definitions.hex_8c.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanScaledMappedRowDetsEqPowMulSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open Pointwise
open GlobalTheory

theorem GlobalTheory.span_twistDets_eq {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    (τ : 𝓞 E →+* 𝓞 K) (τE : E →+* K) (hτ : ∀ x : 𝓞 E, τE x = ((τ x : 𝓞 K) : K)) (p : ℕ)
    (𝔟 : Submodule (𝓞 K) K) (Λ : Submodule (𝓞 E) (Fin p → E)) :
    Submodule.span (𝓞 K) {d | ∃ y : Fin p → Fin p → K,
        (∀ i, y i ∈ {x : Fin p → K | ∃ β ∈ 𝔟, ∃ c ∈ Λ, x = β • fun a => τE (c a)}) ∧ d = (Matrix.of y).det} =
      𝔟 ^ p * Submodule.span (𝓞 K) (τE '' GlobalTheory.IdxTensor.dets E p Λ) := by sorry
