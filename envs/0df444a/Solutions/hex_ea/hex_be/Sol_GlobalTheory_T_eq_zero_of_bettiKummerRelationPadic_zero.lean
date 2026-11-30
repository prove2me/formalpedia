-- Prove2me | solution 1 for GlobalTheory.T.eq_zero_of_bettiKummerRelationPadic_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:31:48.351091+00:00
-- url     : https://prove2.me/submissions/a6e4b5f5-4ffa-4136-b3e3-e18e5797bdb0

import Mathlib
import Definitions.hex_96.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EqZeroOfBettiKummerRelationPadicZero
import Mathlib
import Definitions.hex_91.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HsCodiscreteNeBot
import Definitions.hex_6a.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EqZeroOfBettiKummerRelationPadicZeroStatement
import Theorems.hex_bf.hex_5f.Thm_GlobalTheory_KZ_BettiB_eq_zero_of_btZ_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.BettiB
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε), Function.Injective ε → (∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ Hs ∧ X.an X.jK = (φ : Mero)) → ∀ (N l : ℕ) [Fact l.Prime], 0 < N → ∀ b : X.Fn l, BtZ X N l b 0 → b = 0 := by
  first | exact @GlobalTheory.KZ.BettiB.eq_zero_of_btZ_zero | exact GlobalTheory.KZ.BettiB.eq_zero_of_btZ_zero | (intros; apply GlobalTheory.KZ.BettiB.eq_zero_of_btZ_zero <;> assumption)
end _root_.GlobalTheory.T
