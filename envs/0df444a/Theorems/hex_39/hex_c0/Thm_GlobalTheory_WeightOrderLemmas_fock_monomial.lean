-- Prove2me | Theorems.hex_39.hex_c0.Thm_GlobalTheory_WeightOrderLemmas_fock_monomial
-- name    : GlobalTheory.WeightOrderLemmas.fock_monomial
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:30:53.632453+00:00
-- url     : https://prove2.me/theorems/39c03268-d701-58e2-8206-39d1ea09964d
-- title:
--   Weight Order Lemmas: fock monomial
-- statement:
--   The Weight Order Lemmas construction uses the fock monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L185-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L185-L190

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

theorem GlobalTheory.WeightOrderLemmas.fock_monomial (m : σ →₀ ℕ) (c : K) (g : MvPolynomial σ K) :
    fock σ K (monomial m c) g = c * (fac m * coeff m g) := by sorry
