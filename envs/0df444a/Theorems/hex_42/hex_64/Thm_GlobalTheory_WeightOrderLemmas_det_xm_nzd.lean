-- Prove2me | Theorems.hex_42.hex_64.Thm_GlobalTheory_WeightOrderLemmas_det_xm_nzd
-- name    : GlobalTheory.WeightOrderLemmas.det_xm_nzd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:21:04.050355+00:00
-- url     : https://prove2.me/theorems/42646f31-6930-582b-a4f3-793c4d4c4956
-- title:
--   Weight Order Lemmas: det xm nzd
-- statement:
--   The Weight Order Lemmas construction uses the det xm nzd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L1288-L1321
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L1288-L1321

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
include h

theorem GlobalTheory.WeightOrderLemmas.det_xm_nzd (t : Ix) (g : MvPolynomial (Lt Ix p q n) K) (hg : (xm p q n K t).det * g ∈ II Ix p q n K) :
    g ∈ II Ix p q n K := by sorry
