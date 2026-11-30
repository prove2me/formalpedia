-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.WeightTwoPolynomials.decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:06:58.775326+00:00
-- url     : https://prove2.me/submissions/c4fcbc3a-4a5c-44c0-9b58-d82dbdc54855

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
theorem _root_.solution (Z : Matrix (Fin q → ι) (Fin q → ι) ℂ)
    (hsym : ∀ (σ : Equiv.Perm (Fin q)) I J, Z (I ∘ σ) (J ∘ σ) = Z I J) :
    ((Nat.factorial q : ℕ) : ℂ) • Z = ∑ I, ∑ J, Z I J • symU I J := by
  have key : ∀ (σ : Equiv.Perm (Fin q)) (K L : Fin q → ι),
      ∑ I, ∑ J, Z I J * Matrix.single (I ∘ σ) (J ∘ σ) (1 : ℂ) K L = Z K L := by
    intro σ K L
    rw [Finset.sum_eq_single (K ∘ σ.symm)]
    · rw [Finset.sum_eq_single (L ∘ σ.symm)]
      · have h1 : (K ∘ σ.symm) ∘ σ = K := by funext i; simp
        have h2 : (L ∘ σ.symm) ∘ σ = L := by funext i; simp
        rw [h1, h2, Matrix.single_apply_same, mul_one, hsym]
      · intro J _ hJ
        rw [Matrix.single_apply, if_neg, mul_zero]
        rintro ⟨-, h⟩
        exact hJ (by rw [← h]; funext i; simp)
      · simp
    · intro I _ hI
      refine Finset.sum_eq_zero fun J _ => ?_
      rw [Matrix.single_apply, if_neg, mul_zero]
      rintro ⟨h, -⟩
      exact hI (by rw [← h]; funext i; simp)
    · simp
  ext K L
  simp only [Matrix.smul_apply, Matrix.sum_apply, symU, smul_eq_mul, Finset.mul_sum]
  conv_rhs => enter [2, I]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp only [key, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
end PositivityTheory.KB.BlockInvariants.WeightTwoPolynomials
