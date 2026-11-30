-- Prove2me | solution 1 for GlobalTheory.T.kummerBettiModule_free_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:25:41.478708+00:00
-- url     : https://prove2.me/submissions/c8486ab5-2afb-4d9d-8d23-c15ef73a138b

import Mathlib
import Definitions.hex_0f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerBettiModuleFreeFinite
import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_eb.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerBettiModuleFreeFiniteStatement
import Theorems.hex_c2.hex_1d.Thm_GlobalTheory_KZ_B_free_finite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε), Function.Injective ε → (∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ Hs ∧ X.an X.jK = (φ : Mero)) → ∀ (N l w : ℕ) [Fact l.Prime], l ≠ 2 → 5 ≤ N → Nat.Coprime N l → Odd w → Module.Free ℤ_[l] (X.B N l w) ∧ Module.Finite ℤ_[l] (X.B N l w) := by
  first | exact @GlobalTheory.KZ.B_free_finite | exact GlobalTheory.KZ.B_free_finite | (intros; apply GlobalTheory.KZ.B_free_finite <;> assumption)
end _root_.GlobalTheory.T
