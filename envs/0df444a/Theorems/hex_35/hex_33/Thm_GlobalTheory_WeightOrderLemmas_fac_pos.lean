-- Prove2me | Theorems.hex_35.hex_33.Thm_GlobalTheory_WeightOrderLemmas_fac_pos
-- name    : GlobalTheory.WeightOrderLemmas.fac_pos
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:46:04.513026+00:00
-- url     : https://prove2.me/theorems/35330a84-974d-575a-b810-37829a29ed2f
-- title:
--   Weight Order Lemmas: fac pos
-- statement:
--   The Weight Order Lemmas construction uses the fac pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L171-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L171-L171

import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_WeightVariableFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WeightOrderLemmas
open MvPolynomial
open scoped MonomialOrder
variable {σ : Type} [Fintype σ] {K : Type} [Field K]

theorem GlobalTheory.WeightOrderLemmas.fac_pos (m : σ →₀ ℕ) : 0 < fac m := by sorry
