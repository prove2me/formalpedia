-- Prove2me | Theorems.hex_01.hex_78.Thm_GlobalTheory_T_fixed_of_fixed_inertia_of_fixed_frobenius
-- name    : GlobalTheory.T.fixed_of_fixed_inertia_of_fixed_frobenius
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T15:46:28.96022+00:00
-- url     : https://prove2.me/theorems/01780c23-2cf9-52cc-b230-efb739415f7a
-- title:
--   T: fixed of fixed inertia of fixed frobenius
-- statement:
--   The T construction uses the fixed of fixed inertia of fixed frobenius property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FixedOfInertiaFrobeniusStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FixedOfInertiaFrobeniusStatement.lean#L7-L8

import Mathlib
import Definitions.hex_a6.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixedOfInertiaFrobenius
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_01.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixedOfInertiaFrobeniusStatement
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

theorem GlobalTheory.T.fixed_of_fixed_inertia_of_fixed_frobenius : ∀ (l : ℕ) [Fact l.Prime] (F : GQ l), (∀ (x : Om l) (m : ℕ), 0 < m → ¬ l ∣ m → x ^ m = 1 → F x = x ^ l) → ∀ y : ℂ_[l], (∀ g ∈ (MaximalUnramifiedExtension l).fixingSubgroup, Per.σC g y = y) → Per.σC F y = y → ∀ g : GQ l, Per.σC g y = y := by sorry
