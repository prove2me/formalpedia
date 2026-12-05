-- Prove2me | Theorems.hex_04.hex_df.Thm_Kyprianou_Ch08_StageB_killed_occupation_lintegral_transport
-- name    : Kyprianou.Ch08.StageB.killed_occupation_lintegral_transport
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:16:12.333743+00:00
-- url     : https://prove2.me/theorems/04df2638-91b7-5fe4-8a27-6e20a89ae1e2
-- title:
--   Killed occupation measures integrate arbitrary nonnegative rewards
-- statement:
--   A setwise killed occupation identity yields the matching integral of each measurable nonnegative reward, retaining the exact pre-exit indicator.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open Set MeasureTheory
open scoped NNReal ENNReal

theorem Kyprianou.Ch08.StageB.killed_occupation_lintegral_transport {T Ω E : Type} [MeasurableSpace T] [MeasurableSpace Ω]
    [MeasurableSpace E] (μ : Measure T) (P : Measure Ω) [SFinite P] (U : Measure E)
    (Y : T × Ω → E) (C : Set (T × Ω)) (k : T → ℝ≥0∞)
    (hY : Measurable Y) (hC : MeasurableSet C) (hk : Measurable k)
    (hU : ∀ A : Set E, MeasurableSet A → U A =
      ∫⁻ t, k t * P {ω | (t, ω) ∈ C ∧ Y (t,ω) ∈ A} ∂μ)
    (f : E → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y, f y ∂U) =
      ∫⁻ t, k t * ∫⁻ ω, C.indicator (fun z => f (Y z)) (t,ω) ∂P ∂μ := by sorry
