-- Prove2me | Theorems.hex_0e.hex_05.Thm_UnitaryProducts_switchTime_succ
-- name    : UnitaryProducts.switchTime_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:04:12.891474+00:00
-- url     : https://prove2.me/theorems/0e05fd9f-762d-5717-ab37-a4599688a08c
-- title:
--   Unitary Products: switch Time succ
-- statement:
--   $t_{j+1} = t_j + \tau_j$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Simulation.lean#L440-L441
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Simulation.lean#L440-L441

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

theorem UnitaryProducts.switchTime_succ (τ : ℕ → ℝ) (j : ℕ) : switchTime τ (j + 1) = switchTime τ j + τ j := by sorry
