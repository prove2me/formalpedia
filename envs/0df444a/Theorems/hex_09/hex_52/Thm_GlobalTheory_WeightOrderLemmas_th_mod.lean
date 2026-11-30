-- Prove2me | Theorems.hex_09.hex_52.Thm_GlobalTheory_WeightOrderLemmas_th_mod
-- name    : GlobalTheory.WeightOrderLemmas.th_mod
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:22:32.945161+00:00
-- url     : https://prove2.me/theorems/09526746-793d-50d1-a452-4ac43f5eca99
-- title:
--   Weight Order Lemmas: th mod
-- statement:
--   The Weight Order Lemmas construction uses the th mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L1185-L1206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L1185-L1206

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
open GlobalTheory.FrameRead
variable {Ix : Type} [Fintype Ix] [DecidableEq Ix] {p q n : ℕ} (h : p + q ≤ n) {K : Type} [Field K]

theorem GlobalTheory.WeightOrderLemmas.th_mod (t : Ix) (j : Fin q) (b : Fin n) :
    (xm p q n K t).det * X ((t, Sum.inr j), b) - th h K ((t, Sum.inr j), b) ∈ II Ix p q n K := by sorry
