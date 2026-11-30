-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.WeightTwoPolynomials.blk_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:21:22.7155+00:00
-- url     : https://prove2.me/submissions/bd257241-34b1-45b1-af16-89f70ba9a45e

import Definitions.hex_f7.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_MatDefs
import Definitions.hex_96.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PlacePermOperatorCommutantSpan
import Theorems.hex_e2.hex_0e.Thm_PositivityTheory_KB_BlockInvariants_WeightTwoPolynomials_blk_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants
open PositivityTheory.KB.BlockInvariants.WeightTwoPolynomials
variable {W : Type} [Fintype W] [DecidableEq W] {m q : ℕ}
namespace PositivityTheory.KB.BlockInvariants.WeightTwoPolynomials
theorem _root_.solution {K : Type} (s : Finset K) (d : K → W → Matrix (Fin m) (Fin m) ℂ) :
    blk (∑ k ∈ s, d k) = ∑ k ∈ s, blk (d k) := by
  ext x y; simp only [blk_apply, Matrix.sum_apply, Finset.sum_apply]; split_ifs <;> simp
end PositivityTheory.KB.BlockInvariants.WeightTwoPolynomials
