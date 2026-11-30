-- Prove2me | Theorems.hex_13.hex_fb.Thm_GlobalTheory_WeightOrderLemmas_degree_qf
-- name    : GlobalTheory.WeightOrderLemmas.degree_qf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:21:02.300924+00:00
-- url     : https://prove2.me/theorems/13fbc545-bb62-5ec5-b046-d05937f59be4
-- title:
--   Weight Order Lemmas: degree qf
-- statement:
--   The Weight Order Lemmas construction uses the degree qf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L1224-L1240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L1224-L1240

import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_WeightVariableFormula
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972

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
open GlobalTheory.FrameRead
variable {Ix : Type} [Fintype Ix] [DecidableEq Ix] {p q n : ℕ} (h : p + q ≤ n) {K : Type} [Field K]

theorem GlobalTheory.WeightOrderLemmas.degree_qf (m : MonomialOrder.{0,0} (Lt Ix p q n))
    (hm : ∀ c d : Lt Ix p q n →₀ ℕ, Finsupp.weight wt c < Finsupp.weight wt d → c ≺[m] d) (i : Ix × Fin p × Fin q) :
    (qf xl yl K i : MvPolynomial (Lt Ix p q n) K) ≠ 0 ∧ m.degree (qf xl yl K i) =
      Finsupp.single (xl i (lead h i)) 1 + Finsupp.single (yl i (lead h i)) 1 := by sorry
