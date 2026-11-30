-- Prove2me | Theorems.hex_0a.hex_2e.Thm_GlobalTheory_FockSeq_wt_ne_zero
-- name    : GlobalTheory.FockSeq.wt_ne_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T18:52:24.225198+00:00
-- url     : https://prove2.me/theorems/0a2ed99a-fc84-5b95-b990-729c1a2355ca
-- title:
--   Fock Seq: wt ne zero
-- statement:
--   The Fock Seq construction uses the wt ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ContinuousOfDense.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ContinuousOfDense.lean#L27-L30

import Mathlib
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_91.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousOfDense
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockSeq
open MvPolynomial GlobalTheory.FockAlg
variable {σ : Type}

theorem GlobalTheory.FockSeq.wt_ne_zero (α : σ →₀ ℕ) : wt α ≠ 0 := by sorry
