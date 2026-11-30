-- Prove2me | Theorems.hex_08.hex_2a.Thm_GlobalTheory_WeightOrderLemmas_finite_deg
-- name    : GlobalTheory.WeightOrderLemmas.finite_deg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:20:53.501621+00:00
-- url     : https://prove2.me/theorems/082a8a47-4fe5-5b9d-bab0-e01fed797bcc
-- title:
--   Weight Order Lemmas: finite deg
-- statement:
--   The Weight Order Lemmas construction uses the finite deg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L324-L334
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L324-L334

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
variable {σ ρ : Type} [Fintype ρ] [DecidableEq ρ] {K : Type} [Field K]

theorem GlobalTheory.WeightOrderLemmas.finite_deg [Fintype σ] (w : σ → ρ) (a : ρ → ℕ) :
    Module.Finite K (weightedHomogeneousSubmodule K (fun v => (Pi.single (w v) 1 : ρ → ℕ)) a) := by sorry
