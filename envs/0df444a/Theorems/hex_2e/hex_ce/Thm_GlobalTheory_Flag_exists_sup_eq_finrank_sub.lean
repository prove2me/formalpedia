-- Prove2me | Theorems.hex_2e.hex_ce.Thm_GlobalTheory_Flag_exists_sup_eq_finrank_sub
-- name    : GlobalTheory.Flag.exists_sup_eq_finrank_sub
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:11:08.725902+00:00
-- url     : https://prove2.me/theorems/2ece15f4-a603-573c-811f-e07ee578a7ab
-- title:
--   Flag: exists sup eq finrank sub
-- statement:
--   The Flag construction uses the exists sup eq finrank sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsGlAdaptedBasisMonotoneSubspaceChain.lean#L8-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsGlAdaptedBasisMonotoneSubspaceChain.lean#L8-L21

import Mathlib
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_b5.hex_52.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGlAdaptedBasisMonotoneSubspaceChain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory GlobalTheory.Flag

theorem GlobalTheory.Flag.exists_sup_eq_finrank_sub {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {A B : Submodule K V} (hAB : A ≤ B) :
    ∃ C : Submodule K V, C ⊔ A = B ∧
      Module.finrank K C = Module.finrank K B - Module.finrank K A := by sorry
