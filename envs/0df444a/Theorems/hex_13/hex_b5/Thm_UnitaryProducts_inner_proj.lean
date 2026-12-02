-- Prove2me | Theorems.hex_13.hex_b5.Thm_UnitaryProducts_inner_proj
-- name    : UnitaryProducts.inner_proj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:10:12.469713+00:00
-- url     : https://prove2.me/theorems/13b52205-96c5-50ab-a678-45bd8d9c3a52
-- title:
--   Unitary Products: inner proj
-- statement:
--   `proj b ev S` keeps the coordinates with `ev j ∈ S` and zeroes the others.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean#L107-L110
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean#L107-L110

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

theorem UnitaryProducts.inner_proj (S : Set ℝ) (x : (EuclideanSpace ℂ (Fin d))) (j : Fin d) :
    ⟪b j, proj b ev S x⟫_ℂ = if ev j ∈ S then ⟪b j, x⟫_ℂ else 0 := by sorry
