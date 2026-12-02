-- Prove2me | solution 1 for UnitaryProducts.isDiag_eigenvectorBasis
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:11:54.631178+00:00
-- url     : https://prove2.me/submissions/11d18d72-b2a2-4c16-8380-b28fa18ae853

module
public import Definitions.hex_13.hex_5e.Def_UnitaryProducts_Approximation_Sparse
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator InnerProductSpace
open NormedSpace Set Finset Matrix
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
open Classical
namespace UnitaryProducts
theorem _root_.solution {A : 𝕄} (hA : A.IsHermitian) :
    IsDiag hA.eigenvectorBasis hA.eigenvalues (𝒯 A) := by
  intro j v
  have hsa : IsSelfAdjoint (𝒯 A) := (Matrix.isHermitian_iff_isSelfAdjoint.mp hA).map 𝒯
  have hev : 𝒯 A (hA.eigenvectorBasis j) = ((hA.eigenvalues j : ℝ) : ℂ) • hA.eigenvectorBasis j :=
    by
    apply WithLp.ofLp_injective
    rw [Matrix.ofLp_toEuclideanCLM, WithLp.ofLp_smul, hA.mulVec_eigenvectorBasis j,
      RCLike.real_smul_eq_coe_smul (K := ℂ)]
    rfl
  have hsym := hsa.isSymmetric (hA.eigenvectorBasis j) v
  simp only [ContinuousLinearMap.coe_coe] at hsym
  rw [← hsym, hev, inner_smul_left, Complex.conj_ofReal]
end UnitaryProducts
