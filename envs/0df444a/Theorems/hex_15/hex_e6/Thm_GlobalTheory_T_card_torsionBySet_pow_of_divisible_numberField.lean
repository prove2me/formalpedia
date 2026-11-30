-- Prove2me | Theorems.hex_15.hex_e6.Thm_GlobalTheory_T_card_torsionBySet_pow_of_divisible_numberField
-- name    : GlobalTheory.T.card_torsionBySet_pow_of_divisible_numberField
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:15:41.937145+00:00
-- url     : https://prove2.me/theorems/15e65d8d-c976-4256-8ef9-7372e8e2dc56
-- title:
--   T: card torsion By Set pow of divisible number Field
-- statement:
--   The T construction uses the card torsion By Set pow of divisible number Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardTorsionBySetPowOfDivisibleNumberFieldStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardTorsionBySetPowOfDivisibleNumberFieldStatement.lean#L6-L7

import Mathlib
import Definitions.hex_84.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardTorsionBySetPowOfDivisibleNumberField
import Mathlib
import Definitions.hex_03.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardTorsionBySetPowOfDivisibleNumberFieldStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.card_torsionBySet_pow_of_divisible_numberField : ∀ (F : Type) [Field F] [NumberField F] (M : Type) [AddCommGroup M] [Module (𝓞 F) M] (w0 : Ideal (𝓞 F)) (h : ℕ), w0.IsMaximal → w0 ≠ ⊥ → (∀ c : 𝓞 F, c ≠ 0 → Function.Surjective (fun g : M => c • g)) → Nat.card (Submodule.torsionBySet (𝓞 F) M (w0 : Set (𝓞 F))) = Nat.card (𝓞 F ⧸ w0) ^ h → ∀ j : ℕ, Nat.card (Submodule.torsionBySet (𝓞 F) M ((w0 ^ j : Ideal (𝓞 F)) : Set (𝓞 F))) = Nat.card (𝓞 F ⧸ w0) ^ (j * h) := by sorry
