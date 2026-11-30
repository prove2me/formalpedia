-- Prove2me | solution 1 for GlobalTheory.T.card_killed_by_ideal_mod_int_eq_absNorm_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:22:32.126711+00:00
-- url     : https://prove2.me/submissions/d7e5fe6e-14da-4121-a18d-4588a66dd846

import Mathlib
import Definitions.hex_13.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardKilledByIdealModIntEqAbsNormPow
import Mathlib
import Definitions.hex_c0.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardKilledByIdealModIntEqAbsNormPowStatement
import Theorems.hex_94.hex_14.Thm_GlobalTheory_TorsQuotCount_card_killed_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NumberField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (M : Type) [AddCommGroup M] [Module (𝓞 K) M], Module.Free ℤ M → Module.Finite ℤ M → ∀ (r : ℕ), Module.finrank ℤ M = r * Module.finrank ℚ K → ∀ (𝔟 : Ideal (𝓞 K)) (c : ℕ), 0 < c → (c : 𝓞 K) ∈ 𝔟 → Nat.card {x : M ⧸ (Ideal.span {(c : 𝓞 K)} • (⊤ : Submodule (𝓞 K) M)) // ∀ a ∈ 𝔟, a • x = 0} = Ideal.absNorm 𝔟 ^ r := by
  first | (exact @GlobalTheory.TorsQuotCount.card_killed_eq) | (exact GlobalTheory.TorsQuotCount.card_killed_eq) | (intros; apply GlobalTheory.TorsQuotCount.card_killed_eq <;> assumption)
end _root_.GlobalTheory.T
