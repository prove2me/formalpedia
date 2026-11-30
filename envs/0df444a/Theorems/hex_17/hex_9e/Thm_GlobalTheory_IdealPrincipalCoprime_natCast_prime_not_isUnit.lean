-- Prove2me | Theorems.hex_17.hex_9e.Thm_GlobalTheory_IdealPrincipalCoprime_natCast_prime_not_isUnit
-- name    : GlobalTheory.IdealPrincipalCoprime.natCast_prime_not_isUnit
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:17:26.091136+00:00
-- url     : https://prove2.me/theorems/179efe89-c47f-5a38-aa4e-b6df38652493
-- title:
--   Ideal Principal Coprime: nat Cast prime not is Unit
-- statement:
--   The Ideal Principal Coprime construction uses the nat Cast prime not is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoprimeIdealMulEqSpanNumberField.lean#L6-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoprimeIdealMulEqSpanNumberField.lean#L6-L12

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

theorem GlobalTheory.IdealPrincipalCoprime.natCast_prime_not_isUnit (F : Type) [Field F] [NumberField F] {p : ℕ} (hp : p.Prime) :
    ¬ IsUnit (p : 𝓞 F) := by sorry
