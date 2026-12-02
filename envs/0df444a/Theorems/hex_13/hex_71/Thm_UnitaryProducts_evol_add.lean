-- Prove2me | Theorems.hex_13.hex_71.Thm_UnitaryProducts_evol_add
-- name    : UnitaryProducts.evol_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:05:40.954412+00:00
-- url     : https://prove2.me/theorems/1371d574-b52a-5978-b7eb-0b21314ddd89
-- title:
--   Unitary Products: evol add
-- statement:
--   $e^{-i(u+v)G} = e^{-iuG}e^{-ivG}$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Simulation.lean#L397-L400
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Simulation.lean#L397-L400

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

theorem UnitaryProducts.evol_add (G : 𝕄) (u v : ℝ) : evol G (u + v) = evol G u * evol G v := by sorry
