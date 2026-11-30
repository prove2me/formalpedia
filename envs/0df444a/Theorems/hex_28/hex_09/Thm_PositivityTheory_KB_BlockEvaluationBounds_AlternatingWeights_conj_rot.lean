-- Prove2me | Theorems.hex_28.hex_09.Thm_PositivityTheory_KB_BlockEvaluationBounds_AlternatingWeights_conj_rot
-- name    : PositivityTheory.KB.BlockEvaluationBounds.AlternatingWeights.conj_rot
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:34:49.019318+00:00
-- url     : https://prove2.me/theorems/28091b4c-c880-57f0-864b-71a41ccc37a8
-- title:
--   Alternating Weights: conj rot
-- statement:
--   The Alternating Weights construction uses the conj rot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/OddWeightCycles/Weights.lean#L94-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/OddWeightCycles/Weights.lean#L94-L123

import Definitions.hex_8b.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_OddWeightCycles_WOneOdd
import Definitions.hex_22.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_Weights
import Definitions.hex_0e.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_OddWeightCycles_Weights
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockEvaluationBounds
open BlockInvariants BlockInvariants.AlternatingWeights
open PositivityTheory.KB.BlockEvaluationBounds.AlternatingWeights
variable {L : Type} [Field L] [NumberField L]

theorem PositivityTheory.KB.BlockEvaluationBounds.AlternatingWeights.conj_rot {q : ℕ} (σ : Equiv.Perm (Fin q)) (h : ncyc σ = 1) :
    ∃ c : Equiv.Perm (Fin q), σ = c⁻¹ * finRotate q * c := by sorry
