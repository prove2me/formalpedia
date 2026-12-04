-- Prove2me | Theorems.hex_04.hex_9c.Thm_GlobalTheory_ChainSmul_chainTo_update_of_le
-- name    : GlobalTheory.ChainSmul.chainTo_update_of_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:52:59.97764+00:00
-- url     : https://prove2.me/theorems/049c09e4-0fc1-5c95-bd9b-f5820648fa62
-- title:
--   Chain Smul: chain To update of le
-- statement:
--   The Chain Smul construction uses the chain To update of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LinearMapChainCompositeUpdateSmul.lean#L7-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LinearMapChainCompositeUpdateSmul.lean#L7-L14

import Mathlib
import Definitions.hex_5f.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InvVolConjLevelOne
import Definitions.hex_4a.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LinearMapChainCompositeUpdateSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.FunObj
open GlobalTheory GlobalTheory.ChainSmul

theorem GlobalTheory.ChainSmul.chainTo_update_of_le {V : ℕ → Type} [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
    (k : ∀ j, V j →ₗ[ℂ] V (j + 1)) (j₀ : ℕ) (B : V j₀ →ₗ[ℂ] V (j₀ + 1)) :
    ∀ n, n ≤ j₀ → chainTo (Function.update k j₀ B) n = chainTo k n
  := by sorry
