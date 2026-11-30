-- Prove2me | Theorems.hex_18.hex_20.Thm_GlobalTheory_WeightOrderLemmas_cof_act
-- name    : GlobalTheory.WeightOrderLemmas.cof_act
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:46:04.262551+00:00
-- url     : https://prove2.me/theorems/1820cf9d-d3a7-5d95-aef8-f3f83b7e34b1
-- title:
--   Weight Order Lemmas: cof act
-- statement:
--   The Weight Order Lemmas construction uses the cof act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L922-L949
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L922-L949

import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_WeightVariableFormula
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen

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
open Formalism.GradedWeylDivisibility GlobalTheory.FrameRead Formalism.L2.DIV
open scoped Matrix
variable {Ix : Type} [Fintype Ix] [DecidableEq Ix] {p q n : ℕ} (h : p + q ≤ n) {K : Type} [Field K]

theorem GlobalTheory.WeightOrderLemmas.cof_act (g : Ix → GL (Fin n) K) {a : Row Ix p q → ℕ} {P : MvPolynomial (Lt Ix p q n) K}
    (hP : Deg Prod.fst a P) :
    aeval (val h (gen K n)) (act g P) =
      (∏ t, ((g t : Matrix (Fin n) (Fin n) K).det)⁻¹ ^ (∑ j, a (t, Sum.inr j))) • trAct g (aeval (val h (gen K n)) P) := by sorry
