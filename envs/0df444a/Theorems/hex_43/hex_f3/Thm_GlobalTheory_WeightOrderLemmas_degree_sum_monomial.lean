-- Prove2me | Theorems.hex_43.hex_f3.Thm_GlobalTheory_WeightOrderLemmas_degree_sum_monomial
-- name    : GlobalTheory.WeightOrderLemmas.degree_sum_monomial
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:46:05.674657+00:00
-- url     : https://prove2.me/theorems/43f38e22-1675-53eb-8d04-2f530a0d5635
-- title:
--   Weight Order Lemmas: degree sum monomial
-- statement:
--   The Weight Order Lemmas construction uses the degree sum monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L128-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L128-L161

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
variable {σ : Type}
variable {K : Type} [Field K] (m : MonomialOrder.{0,0} σ)

theorem GlobalTheory.WeightOrderLemmas.degree_sum_monomial {κ : Type} [Fintype κ] (w : σ → ℕ)
    (hm : ∀ c d : σ →₀ ℕ, Finsupp.weight w c < Finsupp.weight w d → c ≺[m] d)
    (e : κ → σ →₀ ℕ) (c : κ → K) (k0 : κ) (h0 : c k0 ≠ 0)
    (h : ∀ k, k ≠ k0 → c k ≠ 0 → Finsupp.weight w (e k) < Finsupp.weight w (e k0)) :
    (∑ k, monomial (e k) (c k)) ≠ 0 ∧ m.degree (∑ k, monomial (e k) (c k)) = e k0 := by sorry
