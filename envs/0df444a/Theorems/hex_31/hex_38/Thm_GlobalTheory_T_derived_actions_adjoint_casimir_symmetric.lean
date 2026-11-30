-- Prove2me | Theorems.hex_31.hex_38.Thm_GlobalTheory_T_derived_actions_adjoint_casimir_symmetric
-- name    : GlobalTheory.T.derived_actions_adjoint_casimir_symmetric
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:02:09.864275+00:00
-- url     : https://prove2.me/theorems/31388eeb-6ca1-5a1d-b9cc-cc43e04d577e
-- title:
--   T: derived actions adjoint casimir symmetric
-- statement:
--   The T construction uses the derived actions adjoint casimir symmetric property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DerivedActionsAdjointCasimirSymmetricStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DerivedActionsAdjointCasimirSymmetricStatement.lean#L7-L8

import Mathlib
import Definitions.hex_78.hex_46.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivedActionsAdjointCasimirSymmetric
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SameBlockOfPosC
import Definitions.hex_69.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivedActionsAdjointCasimirSymmetricStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.derived_actions_adjoint_casimir_symmetric : ∀ (p q : ℕ) (T : GrpData p q) (πU : URep T) (V₁ V₂ : Type) [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂] (a₁ : Mat p q →ₗ[ℂ] Module.End ℂ V₁) (a₂ : Mat p q →ₗ[ℂ] Module.End ℂ V₂) (E₁ : V₁ →ₗ[ℂ] πU.H) (E₂ : V₂ →ₗ[ℂ] πU.H), (∀ Y ∈ upq p q, ∀ x, HasDerivAt (fun t : ℝ => πU.π (T.expt (t • Y)) (E₁ x)) (E₁ (a₁ Y x)) 0) → (∀ Y ∈ upq p q, ∀ y, HasDerivAt (fun t : ℝ => πU.π (T.expt (t • Y)) (E₂ y)) (E₂ (a₂ Y y)) 0) → (∀ Z x y, inner ℂ (E₁ (a₁ Z x)) (E₂ y) = inner ℂ (E₁ x) (E₂ (a₂ (adjZ Z) y))) ∧ ∀ x y, inner ℂ (E₁ (casimir a₁ x)) (E₂ y) = inner ℂ (E₁ x) (E₂ (casimir a₂ y)) := by sorry
