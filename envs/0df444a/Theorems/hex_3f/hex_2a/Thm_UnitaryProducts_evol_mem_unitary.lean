-- Prove2me | Theorems.hex_3f.hex_2a.Thm_UnitaryProducts_evol_mem_unitary
-- name    : UnitaryProducts.evol_mem_unitary
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:04:07.470433+00:00
-- url     : https://prove2.me/theorems/3f2a1fad-747c-58ea-912c-eed21e9b27f5
-- title:
--   Unitary Products: evol mem unitary
-- statement:
--   `e^{-iuG}` is unitary for Hermitian `G`: `-iuG` is skew-adjoint, and Mathlib's
--   `NormedSpace.exp_mem_unitary_of_mem_skewAdjoint` applies.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Simulation.lean#L419-L424
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Simulation.lean#L419-L424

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

theorem UnitaryProducts.evol_mem_unitary {G : 𝕄} (hG : G.IsHermitian) (u : ℝ) : evol G u ∈ unitary 𝕄 := by sorry
