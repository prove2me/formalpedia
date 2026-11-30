-- Prove2me | Theorems.hex_0b.hex_6b.Thm_GlobalTheory_WeightOrderLemmas_prod_emb_monomial
-- name    : GlobalTheory.WeightOrderLemmas.prod_emb_monomial
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:46:15.35106+00:00
-- url     : https://prove2.me/theorems/0b6b3e8c-7da6-5aa6-8137-1c0203bcd2e2
-- title:
--   Weight Order Lemmas: prod emb monomial
-- statement:
--   The Weight Order Lemmas construction uses the prod emb monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L435-L449
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L435-L449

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
open Formalism.GradedWeylDivisibility
variable {K : Type} [Field K] {S : Type} [Fintype S] [DecidableEq S] {n : ℕ}

theorem GlobalTheory.WeightOrderLemmas.prod_emb_monomial (e : S → Fin n × Fin n →₀ ℕ) :
    ∏ s, blockEmb K s (monomial (e s) (1 : K)) =
      monomial (Finsupp.equivFunOnFinite.symm fun v : S × (Fin n × Fin n) => e v.1 v.2) 1 := by sorry
