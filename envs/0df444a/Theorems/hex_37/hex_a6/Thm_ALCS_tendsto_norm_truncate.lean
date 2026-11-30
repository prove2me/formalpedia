-- Prove2me | Theorems.hex_37.hex_a6.Thm_ALCS_tendsto_norm_truncate
-- name    : ALCS.tendsto_norm_truncate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:08:32.646805+00:00
-- url     : https://prove2.me/theorems/37a6d647-5f62-5fc0-bfda-9548dd754261
-- title:
--   ALCS: tendsto norm truncate
-- statement:
--   For `p < ∞`, `‖u‖_{L^p(0, τ)} → 0` as `τ → 0`.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/Lp.lean#L222-L244
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/Lp.lean#L222-L244

module
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Definitions.hex_3f.hex_fe.Def_ALCS_Background_Lp
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter Topology
open scoped ENNReal
variable {U : Type*}
open ALCS
variable [NormedAddCommGroup U]
variable {p : ℝ≥0∞}

theorem ALCS.tendsto_norm_truncate [Fact (1 ≤ p)] (hp : p ≠ ∞) (u : Lp U p muPlus) :
    Tendsto (fun τ => ‖truncate τ u‖) (𝓝 0) (𝓝 0) := by sorry
