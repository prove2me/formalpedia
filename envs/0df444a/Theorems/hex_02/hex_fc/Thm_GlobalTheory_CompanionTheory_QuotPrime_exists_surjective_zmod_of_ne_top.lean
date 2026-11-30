-- Prove2me | Theorems.hex_02.hex_fc.Thm_GlobalTheory_CompanionTheory_QuotPrime_exists_surjective_zmod_of_ne_top
-- name    : GlobalTheory.CompanionTheory.QuotPrime.exists_surjective_zmod_of_ne_top
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:19:30.038043+00:00
-- url     : https://prove2.me/theorems/02fc0720-228c-5994-acfc-82ef0a8207f5
-- title:
--   Quot Prime: exists surjective zmod of ne top
-- statement:
--   The Quot Prime construction uses the exists surjective zmod of ne top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ExistsSurjectiveZmodOfNeZero.lean#L8-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ExistsSurjectiveZmodOfNeZero.lean#L8-L34

import Mathlib
import Definitions.hex_82.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsSurjectiveZmodOfNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped BigOperators ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QuotPrime

theorem GlobalTheory.CompanionTheory.QuotPrime.exists_surjective_zmod_of_ne_top (X : Type*) [AddCommGroup X] [Module.Finite ℤ X]
    (Y : AddSubgroup X) (hY : Y ≠ ⊤) :
    ∃ (l : ℕ) (_ : l.Prime) (ψ : X →+ ZMod l), Function.Surjective ψ ∧ ∀ y ∈ Y, ψ y = 0 := by sorry
