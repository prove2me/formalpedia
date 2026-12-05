-- Prove2me | Theorems.hex_36.hex_b6.Thm_Kyprianou_Ch08_StageB_bounded_stopped_martingale_exponential_weight
-- name    : Kyprianou.Ch08.StageB.bounded_stopped_martingale_exponential_weight
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:26:03.807115+00:00
-- url     : https://prove2.me/theorems/36b6b56a-3f7d-5270-9cf1-3ffd687a4b2e
-- title:
--   Bounded optional sampling with an exponential time weight
-- statement:
--   The exponentially time-weighted value of a right-continuous martingale at a bounded stopping time equals its unweighted terminal mean plus the derivative-weighted integral of its pre-stop values.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Theorems.hex_84.hex_e1.Thm_Kyprianou_Ch03_boundedStoppingDensityEventV1
import Theorems.hex_98.hex_32.Thm_Kyprianou_Ch08_StageB_bounded_stop_exponential_weight_fubini
import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop

set_option autoImplicit false
open Set MeasureTheory Filter Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem Kyprianou.Ch08.StageB.bounded_stopped_martingale_exponential_weight {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m) (Z : ℝ≥0 → Ω → ℝ) (hM : Martingale Z F P)
    (hRight : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun u => Z u w) (Ici t) t)
    (n : ℝ≥0) (ρ : Ω → ℝ≥0)
    (hStop : IsStoppingTime F (fun w => (ρ w : WithTop ℝ≥0)))
    (hb : ∀ w, ρ w ≤ n) (k : ℝ) :
    (∫ w, Real.exp (k * (ρ w : ℝ)) * Z (ρ w) w ∂P) =
      (∫ w, Z n w ∂P) + ∫ s in (0 : ℝ)..(n : ℝ),
        k * Real.exp (k * s) * ∫ w in {w | s < (ρ w : ℝ)}, Z s.toNNReal w ∂P := by sorry
