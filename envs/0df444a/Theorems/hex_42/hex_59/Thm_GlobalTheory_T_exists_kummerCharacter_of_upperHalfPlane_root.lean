-- Prove2me | Theorems.hex_42.hex_59.Thm_GlobalTheory_T_exists_kummerCharacter_of_upperHalfPlane_root
-- name    : GlobalTheory.T.exists_kummerCharacter_of_upperHalfPlane_root
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:08:07.505465+00:00
-- url     : https://prove2.me/theorems/42590fe1-7b99-459e-b4b5-178c676b74fa
-- title:
--   T: exists kummer Character of upper Half Plane root
-- statement:
--   The T construction uses the exists kummer Character of upper Half Plane root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsKummerCharacterOfUpperHalfPlaneRootStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsKummerCharacterOfUpperHalfPlaneRootStatement.lean#L8-L9

import Mathlib
import Definitions.hex_b2.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsKummerCharacterOfUpperHalfPlaneRoot
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_53.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsKummerCharacterOfUpperHalfPlaneRootStatement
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

theorem GlobalTheory.T.exists_kummerCharacter_of_upperHalfPlane_root : ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (l : ℕ) [Fact l.Prime], ∀ n : ℕ, ∀ (x : X.Khat l) (f : X.Kˣ) (a b : ℂ → ℂ), AdicCompletion.eval (idl l) (X.Kl l) n x = X.cls l n f → IsRoot X (l ^ n) f a b → ∃ χ : SL(2, ℤ) → ZMod (l ^ n), Kum X l n x χ := by sorry
