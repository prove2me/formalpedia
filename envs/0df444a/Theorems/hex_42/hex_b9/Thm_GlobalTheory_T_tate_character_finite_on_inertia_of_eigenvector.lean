-- Prove2me | Theorems.hex_42.hex_b9.Thm_GlobalTheory_T_tate_character_finite_on_inertia_of_eigenvector
-- name    : GlobalTheory.T.tate_character_finite_on_inertia_of_eigenvector
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T15:46:39.03037+00:00
-- url     : https://prove2.me/theorems/42b9f64d-5453-571e-958a-0f8658f0913c
-- title:
--   T: tate character finite on inertia of eigenvector
-- statement:
--   The T construction uses the tate character finite on inertia of eigenvector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TateCharacterFiniteOnInertiaOfEigenvectorStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TateCharacterFiniteOnInertiaOfEigenvectorStatement.lean#L7-L8

import Mathlib
import Definitions.hex_5b.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateCharacterFiniteOnInertiaOfEigenvector
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_80.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateCharacterFiniteOnInertiaOfEigenvectorStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.tate_character_finite_on_inertia_of_eigenvector : ∀ (l : ℕ) [Fact l.Prime] (η : GQ l →* ℤ_[l]ˣ) (y : ℂ_[l]), y ≠ 0 → (∀ g : GQ l, Per.σC g y = algebraMap ℚ_[l] ℂ_[l] ((η g : ℤ_[l]) : ℚ_[l]) * y) → ∃ N : ℕ, 0 < N ∧ ∀ γ ∈ (MaximalUnramifiedExtension l).fixingSubgroup, η γ ^ N = 1 := by sorry
