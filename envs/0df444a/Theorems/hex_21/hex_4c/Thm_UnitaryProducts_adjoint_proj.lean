-- Prove2me | Theorems.hex_21.hex_4c.Thm_UnitaryProducts_adjoint_proj
-- name    : UnitaryProducts.adjoint_proj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:11:09.36913+00:00
-- url     : https://prove2.me/theorems/214c7816-8e17-510e-a269-36c878428848
-- title:
--   Unitary Products: adjoint proj
-- statement:
--   `proj b ev S` is self-adjoint.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean#L157-L159
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean#L157-L159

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
variable (b : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d))) (ev : Fin d → ℝ)
open Classical

theorem UnitaryProducts.adjoint_proj (S : Set ℝ) :
    ContinuousLinearMap.adjoint (proj b ev S) = proj b ev S := by sorry
