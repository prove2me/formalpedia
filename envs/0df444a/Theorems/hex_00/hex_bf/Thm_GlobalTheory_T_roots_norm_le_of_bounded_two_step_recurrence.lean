-- Prove2me | Theorems.hex_00.hex_bf.Thm_GlobalTheory_T_roots_norm_le_of_bounded_two_step_recurrence
-- name    : GlobalTheory.T.roots_norm_le_of_bounded_two_step_recurrence
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:00:54.953306+00:00
-- url     : https://prove2.me/theorems/00bf69b8-5ee5-57d6-b42f-20df2cc1bc18
-- title:
--   T: roots norm le of bounded two step recurrence
-- statement:
--   The T construction uses the roots norm le of bounded two step recurrence property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RootsNormLeOfBoundedTwoStepRecurrenceStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RootsNormLeOfBoundedTwoStepRecurrenceStatement.lean#L9-L10

import Mathlib
import Definitions.hex_40.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RootsNormLeOfBoundedTwoStepRecurrence
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_8e.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RootsNormLeOfBoundedTwoStepRecurrenceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.roots_norm_le_of_bounded_two_step_recurrence : ∀ (x y : ℂ) (c : ℕ → ℂ) (C R : ℝ), 0 ≤ R → c 0 = 1 → c 1 = x + y → (∀ r, c (r + 2) = (x + y) * c (r + 1) - x * y * c r) → (∀ r, ‖c r‖ ≤ C * R ^ r) → ‖x‖ ≤ R ∧ ‖y‖ ≤ R := by sorry
