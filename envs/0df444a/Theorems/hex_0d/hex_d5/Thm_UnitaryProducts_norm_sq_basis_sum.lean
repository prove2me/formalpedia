-- Prove2me | Theorems.hex_0d.hex_d5.Thm_UnitaryProducts_norm_sq_basis_sum
-- name    : UnitaryProducts.norm_sq_basis_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:10:35.931414+00:00
-- url     : https://prove2.me/theorems/0dd57ec8-9a25-5ac9-ac20-7d8beaa1f755
-- title:
--   Unitary Products: norm sq basis sum
-- statement:
--   Pythagoras for a finite combination of an orthonormal basis.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean#L79-L83
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean#L79-L83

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

theorem UnitaryProducts.norm_sq_basis_sum (s : Finset (Fin d)) (l : Fin d → ℂ) :
    ‖∑ i ∈ s, l i • b i‖ ^ 2 = ∑ i ∈ s, ‖l i‖ ^ 2 := by sorry
