-- Prove2me | Theorems.hex_14.hex_d9.Thm_Kyprianou_Ch08_StageB_immediate_strict_up_at_finite_stop
-- name    : Kyprianou.Ch08.StageB.immediate_strict_up_at_finite_stop
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:37:50.289039+00:00
-- url     : https://prove2.me/theorems/14d97e7a-eb48-5182-8447-a376c6232110
-- title:
--   Immediate upward regularity at every given finite stopping time
-- statement:
--   If a continuous Lévy process at the origin enters the positive half-line immediately, then after any finite stopping time it almost surely exceeds its stopped value arbitrarily soon.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Theorems.hex_ff.hex_88.Thm_Kyprianou_Ch08_StageB_finite_stop_whole_future_path_law
import Theorems.hex_6a.hex_03.Thm_Kyprianou_Ch08_StageB_raw_measurable_immediate_strict_up

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open Kyprianou.Ch03 Kyprianou.Ch06 Kyprianou.Ch08.StageB

/-- Immediate upward regularity transfers to each finite stopping time,
with all small-time horizons quantified on one conull event. -/

theorem Kyprianou.Ch08.StageB.immediate_strict_up_at_finite_stop {Ω : Type} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ)
    (hB : IsLevyProcess B P) (hNat : IsCompletedNaturalFiltration P B F)
    (hM : ∀ t, Measurable (B t))
    (hCont : ∀ w, Continuous (fun t => B t w))
    (hReg : P {w | firstEntranceTime B 0 (Ioi 0) w = 0} = 1)
    (τ : Ω → ℝ≥0) (hτ : MeasureTheory.IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0)))
    (S : Set ℝ≥0) (hS : S.Countable) (hD : Dense S) :
    ∀ᵐ w ∂P, ∀ ε : ℝ≥0, 0 < ε → ∃ u : ℝ≥0,
      0 < u ∧ u < ε ∧ B (τ w + u) w > B (τ w) w := by sorry
