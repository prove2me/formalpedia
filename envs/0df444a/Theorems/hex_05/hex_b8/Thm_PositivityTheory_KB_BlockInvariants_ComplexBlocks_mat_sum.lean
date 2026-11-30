-- Prove2me | Theorems.hex_05.hex_b8.Thm_PositivityTheory_KB_BlockInvariants_ComplexBlocks_mat_sum
-- name    : PositivityTheory.KB.BlockInvariants.ComplexBlocks.mat_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:25:59.825395+00:00
-- url     : https://prove2.me/theorems/05b8fb76-e983-5adc-86cf-c28daa2bb239
-- title:
--   Complex Blocks: mat sum
-- statement:
--   The Complex Blocks construction uses the mat sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/BlkConjTranspose.lean#L232-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/BlkConjTranspose.lean#L232-L235

import Definitions.hex_e5.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PStab
import Definitions.hex_29.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_BlkConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix UpperTheory.V.KT UpperTheory.V.KL
open Classical
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants PositivityTheory.KB.BlockInvariants.ComplexBlocks
variable {L : Type} [Field L] [NumberField L] {N : ℕ}

theorem PositivityTheory.KB.BlockInvariants.ComplexBlocks.mat_sum {ι : Type} (s : Finset ι) (f : ι → HS L N) (w : InfinitePlace L) :
    mat (∑ i ∈ s, f i) w = ∑ i ∈ s, mat (f i) w := by sorry
