-- Prove2me | Theorems.hex_13.hex_ad.Thm_GlobalTheory_SimpleCharIndep_exists_smul_eq_ite
-- name    : GlobalTheory.SimpleCharIndep.exists_smul_eq_ite
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:06:26.484161+00:00
-- url     : https://prove2.me/theorems/13ad51e0-6e60-43fb-99a6-1dd21b018ee6
-- title:
--   Simple Char Indep: exists smul eq ite
-- statement:
--   The Simple Char Indep construction uses the exists smul eq ite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LinearIndependentTrace.lean#L7-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LinearIndependentTrace.lean#L7-L17

import Mathlib
import Definitions.hex_90.hex_44.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EndoApplyEq
import Definitions.hex_72.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearIndependentTrace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.SimpleCharIndep

theorem GlobalTheory.SimpleCharIndep.exists_smul_eq_ite {R : Type*} [Ring R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [∀ i, IsSimpleModule R (M i)]
    (h : ∀ i j, i ≠ j → ∀ f : M i →ₗ[R] M j, f = 0) (i₀ : ι) (s : ∀ i, Finset (M i)) :
    ∃ r : R, ∀ i, ∀ m ∈ s i, r • m = if i = i₀ then m else 0 := by sorry
