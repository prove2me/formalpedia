-- Prove2me | Theorems.hex_19.hex_d1.Thm_GlobalTheory_WeightOrderLemmas_tens_monomial
-- name    : GlobalTheory.WeightOrderLemmas.tens_monomial
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:46:18.801161+00:00
-- url     : https://prove2.me/theorems/19d16b03-7135-54b5-a974-42e27e3fecd9
-- title:
--   Weight Order Lemmas: tens monomial
-- statement:
--   The Weight Order Lemmas construction uses the tens monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L462-L466
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L462-L466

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

theorem GlobalTheory.WeightOrderLemmas.tens_monomial (φ : S → Module.End K (MvPolynomial (Fin n × Fin n) K)) (m : S × (Fin n × Fin n) →₀ ℕ) :
    tens φ (monomial m 1) = ∏ s, blockEmb K s (φ s (monomial (part m s) 1)) := by sorry
