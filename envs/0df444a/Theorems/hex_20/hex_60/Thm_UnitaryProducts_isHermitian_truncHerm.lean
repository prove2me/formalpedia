-- Prove2me | Theorems.hex_20.hex_60.Thm_UnitaryProducts_isHermitian_truncHerm
-- name    : UnitaryProducts.isHermitian_truncHerm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:06:19.780159+00:00
-- url     : https://prove2.me/theorems/20600853-bedd-50ad-bb6e-d351d6712617
-- title:
--   Unitary Products: is Hermitian trunc Herm
-- statement:
--   $H^{(k)}$ is Hermitian when $H$ is.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Simulation.lean#L524-L527
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Simulation.lean#L524-L527

module
public import Mathlib
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open NormedSpace Complex Set Finset
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.isHermitian_truncHerm (k : ℕ) {A : 𝕄} (hA : A.IsHermitian) :
    (truncHerm k A).IsHermitian := by sorry
