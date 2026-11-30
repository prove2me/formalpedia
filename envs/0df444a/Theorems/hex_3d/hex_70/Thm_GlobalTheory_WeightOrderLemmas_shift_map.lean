-- Prove2me | Theorems.hex_3d.hex_70.Thm_GlobalTheory_WeightOrderLemmas_shift_map
-- name    : GlobalTheory.WeightOrderLemmas.shift_map
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:21:49.29968+00:00
-- url     : https://prove2.me/theorems/3d70a16f-4c0b-520c-ba32-ea718f94a107
-- title:
--   Weight Order Lemmas: shift map
-- statement:
--   The Weight Order Lemmas construction uses the shift map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L1374-L1385
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/WeightVariableFormula.lean#L1374-L1385

import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_WeightVariableFormula
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem GlobalTheory.WeightOrderLemmas.shift_map [Algebra ℚ K] {ρ ρ' : Row Ix p q} {P : MvPolynomial (Lt Ix p q n) ℚ}
    (hP : ∀ c : ℚ, shift ρ ρ' c P = P) (c : K) : shift ρ ρ' c (map (algebraMap ℚ K) P) = map (algebraMap ℚ K) P := by sorry
