-- Prove2me | solution 1 for GlobalTheory.T.kummerCompletion_no_prime_torsion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:39:41.53355+00:00
-- url     : https://prove2.me/submissions/f9df29d5-6354-4c8f-a38c-96033142831f

import Mathlib
import Definitions.hex_5c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCompletionNoPrimeTorsion
import Definitions.hex_91.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HsCodiscreteNeBot
import Definitions.hex_a6.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCompletionNoPrimeTorsionStatement
import Theorems.hex_1e.hex_a3.Thm_GlobalTheory_KZ_BettiB_khat_no_l_torsion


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
theorem _root_.solution : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] {ε : Ω →+* ℂ} (X : Tower Ω ε) (l : ℕ) [Fact l.Prime] (x : X.Khat l), (l : ℤ_[l]) • x = 0 → x = 0 := by
  first | exact @GlobalTheory.KZ.BettiB.khat_no_l_torsion | exact GlobalTheory.KZ.BettiB.khat_no_l_torsion | (intros; apply GlobalTheory.KZ.BettiB.khat_no_l_torsion <;> assumption)
end _root_.GlobalTheory.T
