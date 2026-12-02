-- Prove2me | Theorems.hex_12.hex_41.Thm_UnitaryProducts_abs_eigenvalues_sub_le
-- name    : UnitaryProducts.abs_eigenvalues_sub_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:13:27.321151+00:00
-- url     : https://prove2.me/theorems/1241ed69-19d7-5083-88dc-ac698df3468d
-- title:
--   Unitary Products: abs eigenvalues sub le
-- statement:
--   Weyl's inequality with Mathlib's indexing of `eigenvalues` by the matrix index (the same
--   re-indexing of the sorted list for `A` and for `B`).
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/Weyl.lean#L145-L147
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/Weyl.lean#L145-L147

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

theorem UnitaryProducts.abs_eigenvalues_sub_le {A B : 𝕄} (hA : A.IsHermitian) (hB : B.IsHermitian) (i : Fin d) :
    |hA.eigenvalues i - hB.eigenvalues i| ≤ ‖A - B‖ := by sorry
