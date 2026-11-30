-- Prove2me | Theorems.hex_38.hex_a1.Thm_PositivityTheory_KB_BlockInvariants_ComplexBlocks_Tm_supp
-- name    : PositivityTheory.KB.BlockInvariants.ComplexBlocks.Tm_supp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:26:37.356367+00:00
-- url     : https://prove2.me/theorems/38a1b1b5-045d-5509-96fe-353754103d82
-- title:
--   Complex Blocks: Tm supp
-- statement:
--   The Complex Blocks construction uses the Tm supp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/BlkConjTranspose.lean#L291-L301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/BlkConjTranspose.lean#L291-L301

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
variable {q : ℕ}

theorem PositivityTheory.KB.BlockInvariants.ComplexBlocks.Tm_supp (f : ContinuousMultilinearMap ℝ (fun _ : Fin q => HS L N) ℝ) (I J : Fin q → Ix (InfinitePlace L) N)
    (h : Tm f I J ≠ 0) (i : Fin q) : (I i).1 = (J i).1 := by sorry
