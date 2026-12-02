-- Prove2me | Theorems.hex_15.hex_59.Thm_UnitaryProducts_norm_comp_compression
-- name    : UnitaryProducts.norm_comp_compression
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:11:30.719161+00:00
-- url     : https://prove2.me/theorems/1559cde6-6488-5bd0-acd7-6315b8c8db33
-- title:
--   Unitary Products: norm comp compression
-- statement:
--   The compression of `A - A'` between `P_S(A)` and the complement of `P_{S'}(A')`, read on
--   `EuclideanSpace`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean#L373-L381
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean#L373-L381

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

theorem UnitaryProducts.norm_comp_compression {A A' : 𝕄} (hA : A.IsHermitian) (hA' : A'.IsHermitian)
    (S S' : Set ℝ) :
    ‖(proj hA'.eigenvectorBasis hA'.eigenvalues S'ᶜ).comp
        ((𝒯 A' - 𝒯 A).comp (proj hA.eigenvectorBasis hA.eigenvalues S))‖
      = ‖(1 - specProj hA' S') * (A - A') * specProj hA S‖ := by sorry
