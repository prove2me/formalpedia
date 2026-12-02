-- Prove2me | Theorems.hex_37.hex_8e.Thm_UnitaryProducts_norm_sq_proj_add_compl
-- name    : UnitaryProducts.norm_sq_proj_add_compl
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:10:59.653442+00:00
-- url     : https://prove2.me/theorems/378e95b7-194c-56ac-a510-af4f62eadc1e
-- title:
--   Unitary Products: norm sq proj add compl
-- statement:
--   Pythagoras for the splitting of `x` by `S` and its complement.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean#L120-L124
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean#L120-L124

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

theorem UnitaryProducts.norm_sq_proj_add_compl (S : Set ℝ) (x : (EuclideanSpace ℂ (Fin d))) :
    ‖proj b ev S x‖ ^ 2 + ‖proj b ev Sᶜ x‖ ^ 2 = ‖x‖ ^ 2 := by sorry
