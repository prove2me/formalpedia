-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.WeightTwoPolynomials.tp_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:05:37.644771+00:00
-- url     : https://prove2.me/submissions/f48cea8e-5e92-4685-928c-3b78a22eecaa

import Definitions.hex_f7.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_MatDefs
import Definitions.hex_96.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PlacePermOperatorCommutantSpan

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
variable {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℕ}
namespace PositivityTheory.KB.BlockInvariants.WeightTwoPolynomials
theorem _root_.solution {K : Type} [Fintype K] [DecidableEq K] (M : K → Matrix ι ι ℂ) (c : K → ℂ) :
    tp q (∑ k, c k • M k) = ∑ f : Fin q → K, (∏ j, c (f j)) • mt (fun j => M (f j)) := by
  ext I J
  simp only [tp, mt, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.prod_mul_distrib]
end PositivityTheory.KB.BlockInvariants.WeightTwoPolynomials
