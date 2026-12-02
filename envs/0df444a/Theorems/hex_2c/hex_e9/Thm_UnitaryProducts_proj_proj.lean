-- Prove2me | Theorems.hex_2c.hex_e9.Thm_UnitaryProducts_proj_proj
-- name    : UnitaryProducts.proj_proj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:10:45.825157+00:00
-- url     : https://prove2.me/theorems/2ce98572-d86e-5bdb-b466-d2233077e004
-- title:
--   Unitary Products: proj proj
-- statement:
--   `proj b ev S` is idempotent.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean#L142-L144
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean#L142-L144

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

theorem UnitaryProducts.proj_proj (S : Set ℝ) (x : (EuclideanSpace ℂ (Fin d))) : proj b ev S (proj b ev S x) =
    proj b ev S x := by sorry
