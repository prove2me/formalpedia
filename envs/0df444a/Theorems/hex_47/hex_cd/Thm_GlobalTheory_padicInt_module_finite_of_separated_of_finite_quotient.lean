-- Prove2me | Theorems.hex_47.hex_cd.Thm_GlobalTheory_padicInt_module_finite_of_separated_of_finite_quotient
-- name    : GlobalTheory.padicInt_module_finite_of_separated_of_finite_quotient
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:42:23.823319+00:00
-- url     : https://prove2.me/theorems/47cd8fe4-c989-50dc-b306-eae5c1e2b694
-- title:
--   Global Theory: padic Int module finite of separated of finite quotient
-- statement:
--   The Global Theory construction uses the padic Int module finite of separated of finite quotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PadicIntModuleFiniteOfSeparatedOfFiniteQuotientA.lean#L6-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PadicIntModuleFiniteOfSeparatedOfFiniteQuotientA.lean#L6-L28

import Mathlib
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_a8.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIntModuleFiniteOfSeparatedOfFiniteQuotientA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.padicInt_module_finite_of_separated_of_finite_quotient (l : ℕ) [Fact l.Prime] (X : Type)
    [AddCommGroup X] [Module ℤ_[l] X]
    (hfin : Finite (X ⧸ LinearMap.range (LinearMap.lsmul ℤ_[l] X ((l : ℤ_[l]) ^ 1))))
    (hsep : ∀ x : X, (∀ r : ℕ, ∃ y, (l : ℤ_[l]) ^ r • y = x) → x = 0) :
    Module.Finite ℤ_[l] X := by sorry
