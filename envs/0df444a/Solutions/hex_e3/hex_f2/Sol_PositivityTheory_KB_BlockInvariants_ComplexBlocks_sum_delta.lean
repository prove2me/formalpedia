-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.ComplexBlocks.sum_delta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:29:07.240748+00:00
-- url     : https://prove2.me/submissions/b8e0ad20-080b-40e7-912f-3e67e099168e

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
namespace PositivityTheory.KB.BlockInvariants.ComplexBlocks
theorem _root_.solution (p p' : Ix (InfinitePlace L) N) (c : ℂ)
    (B : Matrix (Ix (InfinitePlace L) N) (Ix (InfinitePlace L) N) ℂ) :
    ∑ x, ∑ y, (if x = p ∧ y = p' then c else 0) * B x y = c * B p p' := by
  rw [Finset.sum_eq_single p, Finset.sum_eq_single p']
  · simp
  · intro b _ hb; simp [hb]
  · simp
  · intro b _ hb; exact Finset.sum_eq_zero fun y _ => by simp [hb]
  · simp
end PositivityTheory.KB.BlockInvariants.ComplexBlocks
