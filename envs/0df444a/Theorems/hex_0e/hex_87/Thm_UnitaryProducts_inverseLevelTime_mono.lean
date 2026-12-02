-- Prove2me | Theorems.hex_0e.hex_87.Thm_UnitaryProducts_inverseLevelTime_mono
-- name    : UnitaryProducts.inverseLevelTime_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:10:16.621159+00:00
-- url     : https://prove2.me/theorems/0e879ada-726b-55d9-a1e7-1eeb9e79a55c
-- title:
--   Unitary Products: inverse Level Time mono
-- statement:
--   **the monotonicity in Remark 3.9**: the checkpoints are nondecreasing, since the sets defining
--   them contain $T$
--   and shrink as $j$ increases.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/ExplicitSchedule.lean#L98-L113
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/ExplicitSchedule.lean#L98-L113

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

theorem UnitaryProducts.inverseLevelTime_mono {φ : ℝ → ℝ} {T : ℝ} {n : ℕ}
    (hT : 0 ≤ T) (hℓ : 0 ≤ φ T - φ 0) :
    Monotone (inverseLevelTime φ T n) := by sorry
