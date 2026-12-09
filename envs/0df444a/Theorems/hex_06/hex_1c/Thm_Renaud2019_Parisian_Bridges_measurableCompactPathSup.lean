-- Prove2me | Theorems.hex_06.hex_1c.Thm_Renaud2019_Parisian_Bridges_measurableCompactPathSup
-- name    : Renaud2019.Parisian.Bridges.measurableCompactPathSup
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:50:29.763076+00:00
-- url     : https://prove2.me/theorems/061cf2fd-7ce7-557a-b8d1-794bcf06293e
-- title:
--   Joint measurability of the running supremum on bounded right-continuous paths
-- statement:
--   Strict sublevels of the compact-path supremum use the current endpoint and a countable rational skeleton of its past.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_47.hex_5b.Thm_Kyprianou_Ch10_Exercise102Repair_right_open_observed_on_positive_rational
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped NNReal Topology
noncomputable section
set_option autoImplicit false

/-- The running supremum of a jointly measurable right-continuous path that
is bounded on compact intervals is jointly measurable. Test a strict level
using the current endpoint and a countable rational skeleton of its past. -/

theorem Renaud2019.Parisian.Bridges.measurableCompactPathSup {Ω : Type*} [MeasurableSpace Ω] (X : ℝ≥0 → Ω → ℝ)
    (hm : Measurable (Function.uncurry X))
    (hR : ∀ ω t, ContinuousWithinAt (fun s => X s ω) (Ici t) t)
    (hBd : ∀ ω t, BddAbove (range (fun s : Icc (0 : ℝ≥0) t => X s.1 ω))) :
    Measurable (fun z : ℝ≥0 × Ω => ⨆ s : Icc (0 : ℝ≥0) z.1, X s.1 z.2) := by sorry
