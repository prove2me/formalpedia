-- Prove2me | Theorems.hex_30.hex_b6.Thm_CompanionTheory_Zuck_cMT_mul
-- name    : CompanionTheory.Zuck.cMT_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:15:11.73437+00:00
-- url     : https://prove2.me/theorems/30b6895b-2441-5d5c-9023-b266b24c3fdd
-- title:
--   Zuck: c MT mul
-- statement:
--   The Zuck construction uses the c MT mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ZuckermanCommutation/ZuckermanFunctors/AdjFromApply.lean#L14-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ZuckermanCommutation/ZuckermanFunctors/AdjFromApply.lean#L14-L28

import Definitions.hex_6e.hex_9d.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_MultOne
import Definitions.hex_4e.hex_bc.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_AdjFromApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped Kronecker
noncomputable section
open CompanionTheory CompanionTheory.Zuck
open BranchingSupport Formalism.FourierDecayAlt.ThreeDimData
variable {k r : ℕ}

theorem CompanionTheory.Zuck.cMT_mul {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} (h : A * Bᵀ = 1) :
    (cM n)ᵀ * (1 : Matrix Unit Unit ℂ) = (A ⊗ₖ B) * (cM n)ᵀ := by sorry
