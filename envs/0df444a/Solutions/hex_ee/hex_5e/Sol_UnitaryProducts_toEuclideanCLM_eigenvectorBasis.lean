-- Prove2me | solution 1 for UnitaryProducts.toEuclideanCLM_eigenvectorBasis
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:18:57.335916+00:00
-- url     : https://prove2.me/submissions/8ebf9fa9-350f-454e-8166-12cbdd0bb88f

module
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator InnerProductSpace
open Finset Matrix Module
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
local notation "𝔼" => EuclideanSpace ℂ (Fin d)
namespace UnitaryProducts
theorem _root_.solution {A : 𝕄} (hA : A.IsHermitian) (j : Fin d) :
    𝒯 A (hA.eigenvectorBasis j) = ((hA.eigenvalues j : ℝ) : ℂ) • hA.eigenvectorBasis j := by
  apply WithLp.ofLp_injective
  rw [Matrix.ofLp_toEuclideanCLM, WithLp.ofLp_smul, hA.mulVec_eigenvectorBasis j,
    RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl
end UnitaryProducts
