-- Prove2me | Theorems.hex_47.hex_e3.Thm_GlobalTheory_WeightOrderLemmas_irr
-- name    : GlobalTheory.WeightOrderLemmas.irr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:52:38.435216+00:00
-- url     : https://prove2.me/theorems/47e30e8c-a690-41d4-b80c-f1e75f6630a8
-- title:
--   Weight Order Lemmas: irr
-- statement:
--   The Weight Order Lemmas construction uses the irr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L657-L672
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L657-L672

import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_WeightVariableFormula
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
variable {n : ℕ}

theorem GlobalTheory.WeightOrderLemmas.irr {K : Type} [Field K] [Algebra ℚ K] (ν : Fin n → ℕ) (hν : Antitone ν)
    (M : Submodule ℚ (MvPolynomial (Fin n × Fin n) ℚ)) (hle : M ≤ dualWeyl ℚ n n ν) (hne : M ≠ ⊥)
    (h : ∀ g : GL (Fin n) ℚ, ∀ f ∈ M, rowAct ℚ (g : Matrix (Fin n) (Fin n) ℚ) f ∈ M)
    (N : Submodule K (MvPolynomial (Fin n × Fin n) K)) (hN : ∀ f ∈ M, map (algebraMap ℚ K) f ∈ N) :
    dualWeyl K n n ν ≤ N := by sorry
