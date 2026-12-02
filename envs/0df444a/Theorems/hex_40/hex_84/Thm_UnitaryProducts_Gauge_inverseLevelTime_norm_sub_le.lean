-- Prove2me | Theorems.hex_40.hex_84.Thm_UnitaryProducts_Gauge_inverseLevelTime_norm_sub_le
-- name    : UnitaryProducts.Gauge.inverseLevelTime_norm_sub_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:10:18.90262+00:00
-- url     : https://prove2.me/theorems/40847fca-da81-512e-b5b7-e440334cd6d5
-- title:
--   Gauge: inverse Level Time norm sub le
-- statement:
--   **the variation bound of Remark 3.9**: on each open piece $(t_j, t_{j+1})$, $\|H(x) - H(y)\| \le
--   (\varphi(T) - \varphi(0))/n$, for a gauge $\varphi$ of $H$ such as its total variation.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/ExplicitSchedule.lean#L161-L174
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/ExplicitSchedule.lean#L161-L174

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

theorem UnitaryProducts.Gauge.inverseLevelTime_norm_sub_le {H : ℝ → 𝕄} {φ : ℝ → ℝ} {T : ℝ}
    (hg : Gauge H φ 0 T) (hT : 0 ≤ T) {n j : ℕ} (hj : j < n)
    {x y : ℝ} (hx : x ∈ Ioo (inverseLevelTime φ T n j) (inverseLevelTime φ T n (j + 1)))
    (hy : y ∈ Ioo (inverseLevelTime φ T n j) (inverseLevelTime φ T n (j + 1))) :
    ‖H x - H y‖ ≤ (φ T - φ 0) / n := by sorry
