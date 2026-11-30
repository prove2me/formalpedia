-- Prove2me | Theorems.hex_2f.hex_e3.Thm_GlobalTheory_WeightOrderLemmas_ideal_shift_of
-- name    : GlobalTheory.WeightOrderLemmas.ideal_shift_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:20:58.204587+00:00
-- url     : https://prove2.me/theorems/2fe38df2-d2c7-5762-91fe-f25a5293c160
-- title:
--   Weight Order Lemmas: ideal shift of
-- statement:
--   The Weight Order Lemmas construction uses the ideal shift of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L1033-L1038
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L1033-L1038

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
open Formalism.GradedWeylDivisibility GlobalTheory.FrameRead Formalism.L2.DIV
open scoped Matrix
variable {Ix : Type} [Fintype Ix] [DecidableEq Ix] {p q n : ℕ} (h : p + q ≤ n) {K : Type} [Field K]

theorem GlobalTheory.WeightOrderLemmas.ideal_shift_of {ρ ρ' : Row Ix p q} {c : K}
    (hq : ∀ i, shift ρ ρ' c (qf xl yl K i) ∈ II Ix p q n K) {P : MvPolynomial (Lt Ix p q n) K}
    (hP : P ∈ II Ix p q n K) : shift ρ ρ' c P ∈ II Ix p q n K := by sorry
