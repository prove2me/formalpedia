-- Prove2me | Theorems.hex_24.hex_cd.Thm_GlobalTheory_WeightOrderLemmas_rowGen_eval
-- name    : GlobalTheory.WeightOrderLemmas.rowGen_eval
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:22:23.392574+00:00
-- url     : https://prove2.me/theorems/24cdd6b2-f59f-555f-b1a4-d22474bc0522
-- title:
--   Weight Order Lemmas: row Gen eval
-- statement:
--   The Weight Order Lemmas construction uses the row Gen eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L585-L606
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L585-L606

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
variable {n : ℕ}

theorem GlobalTheory.WeightOrderLemmas.rowGen_eval (a b : Fin n) (c : ℚ) (f : MvPolynomial (Fin n × Fin n) ℚ) :
    (rowGen ℚ a b f).eval (C c) = rowAct ℚ (1 + Matrix.single b a c) f := by sorry
