-- Prove2me | Theorems.hex_18.hex_6d.Thm_GlobalTheory_wittVector_eq_teichmuller_add
-- name    : GlobalTheory.wittVector_eq_teichmuller_add
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:43:10.920924+00:00
-- url     : https://prove2.me/theorems/186d2389-655b-5650-87ca-c122f40e3bf1
-- title:
--   Global Theory: witt Vector eq teichmuller add
-- statement:
--   The Global Theory construction uses the witt Vector eq teichmuller add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TeichmullerDistinguishedSpanIsPrimeAndNotMem.lean#L32-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TeichmullerDistinguishedSpanIsPrimeAndNotMem.lean#L32-L43

import Mathlib
import Definitions.hex_ee.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WittVectorTeichmullerIsAdicCompleteOfPerfectStatement
import Definitions.hex_7e.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerDistinguishedRegularSequenceStatement
import Definitions.hex_56.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerDistinguishedSpanIsPrimeAndNotMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal
open GlobalTheory

theorem GlobalTheory.wittVector_eq_teichmuller_add (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O]
    [CharP O l] [PerfectRing O l] (a : WittVector l O) :
    ∃ a₁ : WittVector l O, a = WittVector.teichmuller l (a.coeff 0) + ((l : ℕ) : WittVector l O) * a₁ := by sorry
