-- Prove2me | Theorems.hex_27.hex_45.Thm_UnitaryProducts_norm_le_of_apply_le
-- name    : UnitaryProducts.norm_le_of_apply_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:10:51.642167+00:00
-- url     : https://prove2.me/theorems/2745c4c1-7bed-5f57-84a7-c6e264c0834e
-- title:
--   Unitary Products: norm le of apply le
-- statement:
--   `‖M‖` is the best constant in `‖𝒯 M x‖ ≤ C ‖x‖`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean#L330-L332
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean#L330-L332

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

theorem UnitaryProducts.norm_le_of_apply_le {M : 𝕄} {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, ‖𝒯 M x‖ ≤ C * ‖x‖) :
    ‖M‖ ≤ C := by sorry
