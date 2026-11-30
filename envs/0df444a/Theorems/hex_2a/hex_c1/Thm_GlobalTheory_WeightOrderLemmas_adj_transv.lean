-- Prove2me | Theorems.hex_2a.hex_c1.Thm_GlobalTheory_WeightOrderLemmas_adj_transv
-- name    : GlobalTheory.WeightOrderLemmas.adj_transv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:20:34.35355+00:00
-- url     : https://prove2.me/theorems/2ac13de2-c93b-5756-aabe-88ab19b63c33
-- title:
--   Weight Order Lemmas: adj transv
-- statement:
--   The Weight Order Lemmas construction uses the adj transv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L756-L762
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L756-L762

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
variable {Ix : Type} {p q n : ℕ} (h : p + q ≤ n)
variable {K : Type} [Field K]
variable [DecidableEq Ix]

theorem GlobalTheory.WeightOrderLemmas.adj_transv {A : Type} [CommRing A] {l j : Fin n} (hlj : l ≠ j) (c : A) :
    (Matrix.transvection l j c).adjugate = Matrix.transvection l j (-c) := by sorry
