-- Prove2me | Theorems.hex_07.hex_87.Thm_GlobalTheory_IdealPrincipalCoprime_exists_mul_eq_span_coprime
-- name    : GlobalTheory.IdealPrincipalCoprime.exists_mul_eq_span_coprime
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:22:57.617941+00:00
-- url     : https://prove2.me/theorems/0787803e-8bab-4436-9580-0fd87c81ede2
-- title:
--   Ideal Principal Coprime: exists mul eq span coprime
-- statement:
--   The Ideal Principal Coprime construction uses the exists mul eq span coprime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoprimeIdealMulEqSpanNumberField.lean#L14-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoprimeIdealMulEqSpanNumberField.lean#L14-L49

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoprimeIdealMulEqSpanNumberField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NumberField
open GlobalTheory GlobalTheory.IdealPrincipalCoprime

theorem GlobalTheory.IdealPrincipalCoprime.exists_mul_eq_span_coprime : ∀ (F : Type) [Field F] [NumberField F] (p : ℕ), p.Prime →
    ∀ (w : Ideal (𝓞 F)), w ≠ ⊥ → ∃ (g e : 𝓞 F) (𝔟 : Ideal (𝓞 F)), g ≠ 0 ∧ e ∈ w ∧ 1 - e ∈ 𝔟 ∧
      w * 𝔟 = Ideal.span {g} ∧ 𝔟 ⊔ Ideal.span {(p : 𝓞 F)} = ⊤ := by sorry
