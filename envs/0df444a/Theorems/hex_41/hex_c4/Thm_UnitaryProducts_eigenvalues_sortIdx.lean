-- Prove2me | Theorems.hex_41.hex_c4.Thm_UnitaryProducts_eigenvalues_sortIdx
-- name    : UnitaryProducts.eigenvalues_sortIdx
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:13:09.342346+00:00
-- url     : https://prove2.me/theorems/41c47cda-8d01-5cda-b3fb-56bbadae98da
-- title:
--   Unitary Products: eigenvalues sort Idx
-- statement:
--   Mathlib's `eigenvalues` at `sortIdx d j` is the `j`-th sorted eigenvalue `eigenvalues₀ j`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/Weyl.lean#L79-L81
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/Weyl.lean#L79-L81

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

theorem UnitaryProducts.eigenvalues_sortIdx {A : 𝕄} (hA : A.IsHermitian) (j : Fin (Fintype.card (Fin d))) :
    hA.eigenvalues (sortIdx d j) = hA.eigenvalues₀ j := by sorry
