-- Prove2me | solution 1 for UnitaryProducts.toEuclideanCLM_specProj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:10:19.086033+00:00
-- url     : https://prove2.me/submissions/38890d07-7c30-4311-8218-69a9af5fc0d4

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
theorem _root_.solution {A : 𝕄} (hA : A.IsHermitian) (S : Set ℝ) :
    𝒯 (specProj hA S) = proj hA.eigenvectorBasis hA.eigenvalues S :=
  StarAlgEquiv.apply_symm_apply _ _
end UnitaryProducts
