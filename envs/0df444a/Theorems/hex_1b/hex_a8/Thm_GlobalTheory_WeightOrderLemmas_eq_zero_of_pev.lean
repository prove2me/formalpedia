-- Prove2me | Theorems.hex_1b.hex_a8.Thm_GlobalTheory_WeightOrderLemmas_eq_zero_of_pev
-- name    : GlobalTheory.WeightOrderLemmas.eq_zero_of_pev
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:21:01.614151+00:00
-- url     : https://prove2.me/theorems/1ba8924d-860e-5167-98b0-a1a79a46b93b
-- title:
--   Weight Order Lemmas: eq zero of pev
-- statement:
--   The Weight Order Lemmas construction uses the eq zero of pev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L513-L525
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L513-L525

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

theorem GlobalTheory.WeightOrderLemmas.eq_zero_of_pev [Infinite K] (t : S) (G : MvPolynomial (S × (Fin n × Fin n)) K) (h : ∀ z, pev t z G = 0) :
    G = 0 := by sorry
