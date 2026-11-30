-- Prove2me | Theorems.hex_30.hex_9d.Thm_GlobalTheory_WeightOrderLemmas_det_wm_ne
-- name    : GlobalTheory.WeightOrderLemmas.det_wm_ne
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:20:59.494228+00:00
-- url     : https://prove2.me/theorems/309de0b5-cb78-524e-a58e-3f60f6a8f30f
-- title:
--   Weight Order Lemmas: det wm ne
-- statement:
--   The Weight Order Lemmas construction uses the det wm ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L1111-L1135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L1111-L1135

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

theorem GlobalTheory.WeightOrderLemmas.det_wm_ne (t : Ix) : (wm p q n K t).det ≠ 0 := by sorry
