-- Prove2me | Theorems.hex_27.hex_f5.Thm_PositivityTheory_KB_BlockInvariants_ComplexBlocks_uniq
-- name    : PositivityTheory.KB.BlockInvariants.ComplexBlocks.uniq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:26:26.297275+00:00
-- url     : https://prove2.me/theorems/27f5ab49-8f96-584a-be52-1806e76b4a7a
-- title:
--   Complex Blocks: uniq
-- statement:
--   The Complex Blocks construction uses the uniq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/BlkConjTranspose.lean#L347-L360
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/BlkConjTranspose.lean#L347-L360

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

theorem PositivityTheory.KB.BlockInvariants.ComplexBlocks.uniq (A A' : Matrix (Fin q → Ix (InfinitePlace L) N) (Fin q → Ix (InfinitePlace L) N) ℂ)
    (hA : ∀ I J, A I J ≠ 0 → ∀ i, (I i).1 = (J i).1) (hA' : ∀ I J, A' I J ≠ 0 → ∀ i, (I i).1 = (J i).1)
    (h : ∀ Z : Fin q → InfinitePlace L → Matrix (Fin N) (Fin N) ℂ,
      fT' A (fun i => blk (Z i)) = fT' A' (fun i => blk (Z i))) : A = A' := by sorry
