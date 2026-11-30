-- Prove2me | Theorems.hex_44.hex_f6.Thm_GlobalTheory_WeightOrderLemmas_NN_ne
-- name    : GlobalTheory.WeightOrderLemmas.NN_ne
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:20:34.040827+00:00
-- url     : https://prove2.me/theorems/44f6998b-f91f-5cf7-82e9-d8ca7ad149e1
-- title:
--   Weight Order Lemmas: NN ne
-- statement:
--   The Weight Order Lemmas construction uses the NN ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L1471-L1543
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L1471-L1543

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
open Formalism.GradedWeylDivisibility GlobalTheory.FrameRead
variable {Ix : Type} [Fintype Ix] [DecidableEq Ix] {p q n : ℕ} (h : p + q ≤ n) {K : Type} [Field K]

theorem GlobalTheory.WeightOrderLemmas.NN_ne [CharZero K] (t : Ix) (a : Row Ix p q → ℕ) (ha : Antitone fun i => a (t, Sum.inl i))
    (hb : Antitone fun i => a (t, Sum.inr i)) : NN h K t a ≠ ⊥ := by sorry
