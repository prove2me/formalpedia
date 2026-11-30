-- Prove2me | Theorems.hex_1b.hex_01.Thm_GlobalTheory_T_semisimple_tensor_of_semisimple_potentials
-- name    : GlobalTheory.T.semisimple_tensor_of_semisimple_potentials
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:53:46.439248+00:00
-- url     : https://prove2.me/theorems/1b01274b-822b-417f-8230-2ca6fb34637f
-- title:
--   T: semisimple tensor of semisimple potentials
-- statement:
--   The T construction uses the semisimple tensor of semisimple potentials property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SemisimpleTensorOfSemisimplePotentialsStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SemisimpleTensorOfSemisimplePotentialsStatement.lean#L8-L9

import Mathlib
import Definitions.hex_d3.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SemisimpleTensorOfSemisimplePotentials
import Mathlib
import Definitions.hex_9e.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LiftApplyOfMemAdmissibleSubalgebra
import Definitions.hex_01.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SemisimpleTensorOfSemisimplePotentialsStatement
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

theorem GlobalTheory.T.semisimple_tensor_of_semisimple_potentials : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε), Function.Injective ε → (∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ Hs ∧ X.an X.jK = (φ : Mero)) → ∀ (N l w : ℕ) [Fact l.Prime], l ≠ 2 → 5 ≤ N → Nat.Coprime N l → Odd w → ∀ {E : Type} [Field E] [Algebra ℤ_[l] E] (ι : E ≃+* ℂ) (lam : Letter → E), SSPotB N l w (fun T => ι (lam T)) → X.SSBB N l w E lam := by sorry
