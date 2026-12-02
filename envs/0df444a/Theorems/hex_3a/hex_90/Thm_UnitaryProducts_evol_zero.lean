-- Prove2me | Theorems.hex_3a.hex_90.Thm_UnitaryProducts_evol_zero
-- name    : UnitaryProducts.evol_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:05:38.49703+00:00
-- url     : https://prove2.me/theorems/3a900371-b4fc-537b-9352-552056727fe6
-- title:
--   Unitary Products: evol zero
-- statement:
--   $e^{-i0G} = 1$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Simulation.lean#L394-L394
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Simulation.lean#L394-L394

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

theorem UnitaryProducts.evol_zero (G : 𝕄) : evol G 0 = 1 := by sorry
