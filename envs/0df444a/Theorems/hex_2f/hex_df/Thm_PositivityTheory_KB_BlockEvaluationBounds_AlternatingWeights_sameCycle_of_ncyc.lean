-- Prove2me | Theorems.hex_2f.hex_df.Thm_PositivityTheory_KB_BlockEvaluationBounds_AlternatingWeights_sameCycle_of_ncyc
-- name    : PositivityTheory.KB.BlockEvaluationBounds.AlternatingWeights.sameCycle_of_ncyc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:34:48.976841+00:00
-- url     : https://prove2.me/theorems/2fdf8bc7-db39-593e-a123-c8d69b016157
-- title:
--   Alternating Weights: same Cycle of ncyc
-- statement:
--   The Alternating Weights construction uses the same Cycle of ncyc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/OddWeightCycles/Weights.lean#L90-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/OddWeightCycles/Weights.lean#L90-L92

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

theorem PositivityTheory.KB.BlockEvaluationBounds.AlternatingWeights.sameCycle_of_ncyc {q : ℕ} (σ : Equiv.Perm (Fin q)) (h : ncyc σ = 1) (x y : Fin q) : σ.SameCycle x y := by sorry
