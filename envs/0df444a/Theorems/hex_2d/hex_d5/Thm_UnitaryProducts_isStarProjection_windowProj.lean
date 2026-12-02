-- Prove2me | Theorems.hex_2d.hex_d5.Thm_UnitaryProducts_isStarProjection_windowProj
-- name    : UnitaryProducts.isStarProjection_windowProj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:15:29.370124+00:00
-- url     : https://prove2.me/theorems/2dd52dfc-3acb-5f49-bd4c-ff7e354588c0
-- title:
--   Unitary Products: is Star Projection window Proj
-- statement:
--   The window projector $P_{[m-c,m+c]}(A)$ is an orthogonal projection; in the junk case
--   (`A` not Hermitian) it is `0`, also a projection.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Comparison/DiscreteAdiabatic.lean#L31-L34
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Comparison/DiscreteAdiabatic.lean#L31-L34

module
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Definitions.hex_65.hex_55.Def_UnitaryProducts_Comparison_DiscreteAdiabatic
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator InnerProductSpace
open NormedSpace Complex Set Finset Matrix
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.isStarProjection_windowProj (m c : ℝ) (A : 𝕄) : IsStarProjection (windowProj m c A) := by sorry
