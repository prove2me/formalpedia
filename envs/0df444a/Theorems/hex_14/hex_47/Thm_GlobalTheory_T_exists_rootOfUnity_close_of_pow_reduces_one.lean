-- Prove2me | Theorems.hex_14.hex_47.Thm_GlobalTheory_T_exists_rootOfUnity_close_of_pow_reduces_one
-- name    : GlobalTheory.T.exists_rootOfUnity_close_of_pow_reduces_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:21:03.763386+00:00
-- url     : https://prove2.me/theorems/144706eb-5d40-42f7-b856-29c8457a64c7
-- title:
--   T: exists root Of Unity close of pow reduces one
-- statement:
--   The T construction uses the exists root Of Unity close of pow reduces one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsRootOfUnityCloseOfPowReducesOneStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsRootOfUnityCloseOfPowReducesOneStatement.lean#L8-L9

import Mathlib
import Definitions.hex_71.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRootOfUnityCloseOfPowReducesOne
import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_42.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRootOfUnityCloseOfPowReducesOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_rootOfUnity_close_of_pow_reduces_one : ∀ {Ω K : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] [Field K] [Algebra Ω K] (W : ValuationSubring K) (x : K) (N : ℕ), 0 < N → W.valuation (x ^ N - 1) < 1 → ∃ ζ : Ω, ζ ^ N = 1 ∧ W.valuation (x - algebraMap Ω K ζ) < 1 := by sorry
