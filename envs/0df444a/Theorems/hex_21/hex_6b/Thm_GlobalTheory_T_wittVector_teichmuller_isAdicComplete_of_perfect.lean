-- Prove2me | Theorems.hex_21.hex_6b.Thm_GlobalTheory_T_wittVector_teichmuller_isAdicComplete_of_perfect
-- name    : GlobalTheory.T.wittVector_teichmuller_isAdicComplete_of_perfect
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:21:21.255685+00:00
-- url     : https://prove2.me/theorems/216b02ea-fd51-539b-92c2-3b8029cec698
-- title:
--   T: witt Vector teichmuller is Adic Complete of perfect
-- statement:
--   The T construction uses the witt Vector teichmuller is Adic Complete of perfect property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WittVectorTeichmullerIsAdicCompleteOfPerfectStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WittVectorTeichmullerIsAdicCompleteOfPerfectStatement.lean#L5-L6

import Mathlib
import Definitions.hex_55.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WittVectorTeichmullerIsAdicCompleteOfPerfect
import Definitions.hex_ee.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WittVectorTeichmullerIsAdicCompleteOfPerfectStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.wittVector_teichmuller_isAdicComplete_of_perfect : ∀ (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O] [CharP O l] [PerfectRing O l] (x : O), x ≠ 0 → IsAdicComplete (Ideal.span {x}) O → IsAdicComplete (Ideal.span {WittVector.teichmuller l x}) (WittVector l O) ∧ IsAdicComplete (Ideal.span {((l : ℕ) : WittVector l O)} ⊔ Ideal.span {WittVector.teichmuller l x}) (WittVector l O) := by sorry
