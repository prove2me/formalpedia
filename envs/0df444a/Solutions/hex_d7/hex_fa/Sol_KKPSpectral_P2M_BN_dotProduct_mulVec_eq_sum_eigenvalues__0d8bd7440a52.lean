-- Prove2me | solution 1 for KKPSpectral.P2M_BN_dotProduct_mulVec_eq_sum_eigenvalues__0d8bd7440a52
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T02:50:35.058749+00:00
-- url     : https://prove2.me/submissions/4951be70-eee3-4a8d-aa3d-173647b6cdf6

module
public import Definitions.hex_ed.hex_91.Def_KKPSpectral_BN_Basic_Spectrum
public import Definitions.hex_3c.hex_73.Def_KKPSpectral_BN_Definition
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Definitions.hex_f3.hex_b7.Def_KKPSpectral_BN_Spectral_Interlace
public import Theorems.hex_e1.hex_61.Thm_KKPSpectral_BN_posPart_apply
attribute [local simp] KKPSpectral.BN.posPart_apply



set_option autoImplicit true
@[expose] public section
public section
open BN
open Matrix Module WithLp
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {A : Matrix n n ℝ}
namespace BN
theorem _root_.solution (hA : A.IsHermitian) (x : n → ℝ) :
    x ⬝ᵥ A *ᵥ x =
      ∑ i, hA.eigenvalues₀ i *
        euclInner ((isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis
          finrank_euclideanSpace i) (toLp 2 x) ^ 2 := by
  let hT := (isSymmetric_toEuclideanLin_iff (A := A)).mpr hA
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  let xE : EuclideanSpace ℝ n := toLp 2 x
  have hinter : euclInner xE (A.toEuclideanLin xE) = x ⬝ᵥ A *ᵥ x := by
    simp only [euclInner, xE]
    change Inner.inner (𝕜 := ℝ) (toLp 2 x) (toLp 2 (A *ᵥ x)) = _
    rw [EuclideanSpace.inner_toLp_toLp]
    simp [dotProduct_comm]
  have hTx : A.toEuclideanLin xE =
      ∑ i, (hA.eigenvalues₀ i * Inner.inner (𝕜 := ℝ) (b i) xE) • b i := by
    conv_lhs => rw [← b.sum_repr' xE]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hT.apply_eigenvectorBasis, smul_smul, mul_comm]
    rfl
  simp only [euclInner] at hinter ⊢
  rw [← hinter, hTx, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_right xE (b i), real_inner_comm xE]
  ring
end BN
