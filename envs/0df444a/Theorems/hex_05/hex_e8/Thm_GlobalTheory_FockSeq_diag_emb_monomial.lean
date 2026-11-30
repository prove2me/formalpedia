-- Prove2me | Theorems.hex_05.hex_e8.Thm_GlobalTheory_FockSeq_diag_emb_monomial
-- name    : GlobalTheory.FockSeq.diag_emb_monomial
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T22:19:30.400827+00:00
-- url     : https://prove2.me/theorems/05e8b485-1d79-4e76-a89a-bde564d15f20
-- title:
--   Fock Seq: diag emb monomial
-- statement:
--   The Fock Seq construction uses the diag emb monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ContinuousOfDense.lean#L106-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ContinuousOfDense.lean#L106-L113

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
variable [DecidableEq σ]

theorem GlobalTheory.FockSeq.diag_emb_monomial (c : (σ →₀ ℕ) → ℂ) (hc : ∀ α, ‖c α‖ = 1) (α : σ →₀ ℕ) (a : ℂ) :
    diag c hc (emb σ (monomial α a)) = c α • emb σ (monomial α a) := by sorry
