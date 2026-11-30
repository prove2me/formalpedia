-- Prove2me | solution 1 for P2M_PositivityTheory_KB_BlockInvariants_ComplexBlocks_fT__conj_731828a8437c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:44:06.421549+00:00
-- url     : https://prove2.me/submissions/7b926884-f3d5-46a2-985d-eaeb7d21ca41

import Definitions.hex_e5.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PStab
import Definitions.hex_29.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_BlkConjTranspose
import Theorems.hex_c2.hex_cd.Thm_PositivityTheory_KB_BlockInvariants_ComplexBlocks_prod_sum_sum
import Theorems.hex_2b.hex_fe.Thm_PositivityTheory_KB_BlockInvariants_ComplexBlocks_sum4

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
variable {ι : Type} [Fintype ι] {q : ℕ}
namespace PositivityTheory.KB.BlockInvariants.ComplexBlocks
theorem _root_.solution (A : Matrix (Fin q → ι) (Fin q → ι) ℂ) (P : Matrix ι ι ℂ) (B : Fin q → Matrix ι ι ℂ) :
    fT' A (fun i => P * B i * Pᴴ) = fT' (tp q Pᵀ * A * tp q (P.map star)) B := by
  have h1 : ∀ (b : Matrix ι ι ℂ) (x y : ι), (P * b * Pᴴ) x y = ∑ u, ∑ v, P x u * b u v * star (P y v) := by
    intro b x y
    simp only [mul_apply, conjTranspose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  unfold fT'
  simp only [h1, prod_sum_sum, Finset.mul_sum]
  rw [sum4]
  refine Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun V _ => ?_
  simp only [mul_apply, tp, of_apply, transpose_apply, map_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun I _ => ?_
  simp only [Finset.prod_mul_distrib]
  ring
end PositivityTheory.KB.BlockInvariants.ComplexBlocks
