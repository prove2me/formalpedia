-- Prove2me | solution 1 for GlobalTheory.T.kummerCharacters_eqOn_principalCongruence
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:25:03.031065+00:00
-- url     : https://prove2.me/submissions/8ccc4f6c-16e6-4fc6-b52b-bc3efdd2fdaa

import Mathlib
import Definitions.hex_d0.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCharactersEqOnPrincipalCongruence
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_16.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCharactersEqOnPrincipalCongruenceStatement
import Theorems.hex_27.hex_d8.Thm_GlobalTheory_KZ_H3_kum_near


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (l : ℕ) [Fact l.Prime], ∀ n : ℕ, ∀ (x : X.Khat l) (χ χ' : SL(2, ℤ) → ZMod (l ^ n)), Kum X l n x χ → Kum X l n x χ' → Near χ χ' := by
  first | exact @GlobalTheory.KZ.H3.kum_near | exact GlobalTheory.KZ.H3.kum_near | (intros; apply GlobalTheory.KZ.H3.kum_near <;> assumption)
end _root_.GlobalTheory.T
