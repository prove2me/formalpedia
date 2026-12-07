-- Prove2me | Theorems.hex_07.hex_ac.Thm_Kyprianou_Ch10_Exercise102Repair_time_integrated_section_measures_tendsto_union
-- name    : Kyprianou.Ch10.Exercise102Repair.time_integrated_section_measures_tendsto_union
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T17:15:34.804292+00:00
-- url     : https://prove2.me/theorems/07acfbe3-d276-554e-9604-a941242db427
-- title:
--   Occupation integrals of increasing product events converge
-- statement:
--   Product measurability and monotone convergence identify the limit as the section measures of the union.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Order.MonotoneConvergence
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal Topology

theorem Kyprianou.Ch10.Exercise102Repair.time_integrated_section_measures_tendsto_union
    {I Ω : Type*} [MeasurableSpace I] [MeasurableSpace Ω]
    (M : Measure I) (P : Measure Ω) [SFinite P]
    (D : ℕ → Set (I × Ω)) (Dlim : Set (I × Ω))
    (hD : ∀ n, MeasurableSet (D n)) (hMono : Monotone D) (hUnion : (⋃ n, D n) = Dlim) :
    Tendsto
      (fun n => ∫⁻ t, P {w | (t,w) ∈ D n} ∂M) atTop
      (𝓝 (∫⁻ t, P {w | (t,w) ∈ Dlim} ∂M)) := by sorry
