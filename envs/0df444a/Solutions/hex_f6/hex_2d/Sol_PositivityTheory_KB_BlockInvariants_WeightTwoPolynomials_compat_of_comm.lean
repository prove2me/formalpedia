-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.WeightTwoPolynomials.compat_of_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:19:59.879409+00:00
-- url     : https://prove2.me/submissions/e0040b63-1745-4819-91f7-6d2a56e8aa18

import Definitions.hex_f7.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_MatDefs
import Definitions.hex_96.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PlacePermOperatorCommutantSpan
import Theorems.hex_5b.hex_69.Thm_P2M_PositivityTheory_KB_BlockInvariants_WeightTwoPolynomials_mul_perm__718d99a21f07
import Theorems.hex_9b.hex_67.Thm_P2M_PositivityTheory_KB_BlockInvariants_WeightTwoPolynomials_perm__mul_bca0f407e2dc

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
theorem _root_.solution (Z : Matrix (Fin q → Ix W m) (Fin q → Ix W m) ℂ)
    (hZ : ∀ (σ : Equiv.Perm (Fin q)) (w : Fin q → W), Z * perm' σ w = perm' σ w * Z)
    (I J : Fin q → Ix W m) (h : Z I J ≠ 0) : ∀ i, (I i).1 = (J i).1 := by
  have := congrFun (congrFun (hZ 1 fun i => (J i).1) I) J
  rw [mul_perm', perm'_mul] at this
  have e1 : J ∘ (1 : Equiv.Perm (Fin q)).symm = J := by funext i; rfl
  rw [e1] at this
  rw [if_pos (fun _ => rfl)] at this
  by_contra hne
  rw [if_neg hne] at this
  exact h this
end PositivityTheory.KB.BlockInvariants.WeightTwoPolynomials
