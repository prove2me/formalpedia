-- Prove2me | Theorems.hex_3e.hex_f6.Thm_GlobalTheory_T_isKummerCharacterAtLevel_padicInt_smul
-- name    : GlobalTheory.T.isKummerCharacterAtLevel_padicInt_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:50:44.885422+00:00
-- url     : https://prove2.me/theorems/3ef6eaad-bd3d-5d2e-a6c7-4e1062bad156
-- title:
--   T: is Kummer Character At Level padic Int smul
-- statement:
--   The T construction uses the is Kummer Character At Level padic Int smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsKummerCharacterAtLevelPadicIntSmulStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsKummerCharacterAtLevelPadicIntSmulStatement.lean#L8-L9

import Mathlib
import Definitions.hex_4a.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsKummerCharacterAtLevelPadicIntSmul
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_a3.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsKummerCharacterAtLevelPadicIntSmulStatement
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

theorem GlobalTheory.T.isKummerCharacterAtLevel_padicInt_smul : ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (l : ℕ) [Fact l.Prime], ∀ n : ℕ, ∀ (c : ℤ_[l]) (x : X.Khat l) (χ : SL(2, ℤ) → ZMod (l ^ n)), Kum X l n x χ → Kum X l n (c • x) (fun δ => PadicInt.toZModPow n c * χ δ) := by sorry
