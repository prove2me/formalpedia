-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.ComplexBlocks.herm_decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:02:10.220993+00:00
-- url     : https://prove2.me/submissions/64faeec7-677b-423e-8731-e97eb57552c5

import Definitions.hex_e5.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PStab
import Definitions.hex_29.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_BlkConjTranspose
import Theorems.hex_95.hex_42.Thm_PositivityTheory_KB_BlockInvariants_ComplexBlocks_blk_expand
import Theorems.hex_50.hex_cc.Thm_PositivityTheory_KB_BlockInvariants_ComplexBlocks_lc_herm
import Theorems.hex_05.hex_b8.Thm_PositivityTheory_KB_BlockInvariants_ComplexBlocks_mat_sum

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
theorem _root_.solution (Y : HS L N) : Y = ∑ k : K L N, coef k Y • MH k := by
  refine HS_ext fun w => ?_
  ext a b
  have h := congrFun (congrFun (blk_expand (fun w => mat Y w)) (w, a)) (w, b)
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, lc_herm] at h
  simp only [blk, of_apply, if_true] at h
  rw [h, mat_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Complex.real_smul]
end PositivityTheory.KB.BlockInvariants.ComplexBlocks
