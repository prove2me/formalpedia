-- Prove2me | Theorems.hex_09.hex_af.Thm_UnitaryProducts_level_bdd
-- name    : UnitaryProducts.level_bdd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:07:51.936689+00:00
-- url     : https://prove2.me/theorems/09af939d-1195-5ac3-985d-ebe73ec4dcc4
-- title:
--   Unitary Products: level bdd
-- statement:
--   The set defining $t_j$ is bounded below by $0$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/ExplicitSchedule.lean#L71-L73
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/ExplicitSchedule.lean#L71-L73

module
public import Definitions.hex_ea.hex_6b.Def_UnitaryProducts_Approximation_SimulationError
public import Definitions.hex_6a.hex_9c.Def_UnitaryProducts_Evolution_ExplicitSchedule
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator Topology
open Complex Set MeasureTheory
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.level_bdd (φ : ℝ → ℝ) (T : ℝ) (n j : ℕ) :
    BddBelow {x ∈ Icc 0 T | (j : ℝ) * (φ T - φ 0) / n ≤ φ x - φ 0} := by sorry
