-- Prove2me | solution 1 for BN.dotProduct_mulVec_le_lambdaSecond_of_orthogonal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:54:27.348841+00:00
-- url     : https://prove2.me/submissions/c41aab50-4177-4646-8912-71eba7b9f8a1

import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Definitions.hex_c3.hex_0d.Def_BN_Definition
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_13.hex_57.Def_BN_Spectral_Interlace
import Theorems.hex_72.hex_3c.Thm_P2M_BN_dotProduct_mulVec_eq_sum_eigenvalues__0d8bd7440a52
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply



set_option autoImplicit true
open BN
open Matrix Module WithLp
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {A : Matrix n n ℝ}
namespace BN
theorem _root_.solution (hA : A.IsHermitian)
    [Nontrivial n] {x : n → ℝ} (hx : ∑ k, x k ^ 2 = 1)
    (horth :
      euclInner ((isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis finrank_euclideanSpace
          ⟨0, Fintype.card_pos⟩)
        (toLp 2 x) = 0) :
    x ⬝ᵥ A *ᵥ x ≤ lambdaSecond hA := by
  rw [dotProduct_mulVec_eq_sum_eigenvalues₀ hA]
  let b := (isSymmetric_toEuclideanLin_iff (A := A)).mpr hA |>.eigenvectorBasis
    finrank_euclideanSpace
  let i0 : Fin (Fintype.card n) := ⟨0, Fintype.card_pos⟩
  let i1 : Fin (Fintype.card n) := ⟨1, Fintype.one_lt_card⟩
  have hsumc : ∑ i, euclInner (b i) (toLp 2 x) ^ 2 = 1 := by
    have hnorm : ‖b.repr (toLp 2 x)‖ = ‖toLp 2 x‖ := b.repr.norm_map _
    have hE : ‖toLp 2 x‖ ^ 2 = ∑ k, x k ^ 2 :=
      EuclideanSpace.real_norm_sq_eq (toLp 2 x)
    have hrepr : ‖b.repr (toLp 2 x)‖ ^ 2 = ∑ i, euclInner (b i) (toLp 2 x) ^ 2 := by
      simpa [euclInner, OrthonormalBasis.repr_apply_apply] using
        EuclideanSpace.real_norm_sq_eq (b.repr (toLp 2 x))
    rw [← hrepr, hnorm, hE, hx]
  have hz : euclInner (b i0) (toLp 2 x) ^ 2 = 0 :=
    sq_eq_zero_iff.mpr (by simpa [i0, b] using horth)
  have hrest : ∑ i ∈ Finset.univ.erase i0, euclInner (b i) (toLp 2 x) ^ 2 = 1 := by
    have hsplit := Finset.sum_erase_add Finset.univ
      (fun i => euclInner (b i) (toLp 2 x) ^ 2) (Finset.mem_univ i0)
    rw [hsumc, hz, add_zero] at hsplit
    exact hsplit
  have hle : ∀ i ∈ Finset.univ.erase i0,
      hA.eigenvalues₀ i * euclInner (b i) (toLp 2 x) ^ 2 ≤
        lambdaSecond hA * euclInner (b i) (toLp 2 x) ^ 2 := by
    intro i hi
    have hi0 : i ≠ i0 := Finset.ne_of_mem_erase hi
    have h01 : i1 ≤ i := by
      refine Fin.le_iff_val_le_val.mpr ?_
      have : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
      exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero this)
    exact mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone h01) (sq_nonneg _)
  calc
    ∑ i, hA.eigenvalues₀ i * euclInner (b i) (toLp 2 x) ^ 2
        = hA.eigenvalues₀ i0 * euclInner (b i0) (toLp 2 x) ^ 2 +
            ∑ i ∈ Finset.univ.erase i0,
              hA.eigenvalues₀ i * euclInner (b i) (toLp 2 x) ^ 2 := by
          rw [add_comm, Finset.sum_erase_add _ _ (Finset.mem_univ i0)]
    _ = ∑ i ∈ Finset.univ.erase i0,
          hA.eigenvalues₀ i * euclInner (b i) (toLp 2 x) ^ 2 := by
          simp [hz]
    _ ≤ ∑ i ∈ Finset.univ.erase i0,
          lambdaSecond hA * euclInner (b i) (toLp 2 x) ^ 2 :=
          Finset.sum_le_sum hle
    _ = lambdaSecond hA * ∑ i ∈ Finset.univ.erase i0,
          euclInner (b i) (toLp 2 x) ^ 2 := by
          rw [Finset.mul_sum]
    _ = lambdaSecond hA := by simp [hrest]
end BN
