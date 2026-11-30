-- Prove2me | Theorems.hex_48.hex_39.Thm_PositivityTheory_KB_BlockInvariants_AlternatingWeights_alt_comp
-- name    : PositivityTheory.KB.BlockInvariants.AlternatingWeights.alt_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:25:23.453134+00:00
-- url     : https://prove2.me/theorems/48398ef4-997a-5e0d-a975-16ea935afc97
-- title:
--   Alternating Weights: alt comp
-- statement:
--   The Alternating Weights construction uses the alt comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/Weights.lean#L30-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/Weights.lean#L30-L37

import Definitions.hex_e5.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PStab
import Definitions.hex_22.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_Weights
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
open scoped Kronecker
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants
open PositivityTheory.KB.BlockInvariants.AlternatingWeights
variable {L : Type} [Field L] [NumberField L]

theorem PositivityTheory.KB.BlockInvariants.AlternatingWeights.alt_comp {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {q : ℕ} (f : ContinuousMultilinearMap ℝ (fun _ : Fin q => F) ℝ) (P : E →L[ℝ] F) :
    (ContinuousMultilinearMap.alternatization f).compContinuousLinearMap P =
      ContinuousMultilinearMap.alternatization (f.compContinuousLinearMap fun _ => P) := by sorry
