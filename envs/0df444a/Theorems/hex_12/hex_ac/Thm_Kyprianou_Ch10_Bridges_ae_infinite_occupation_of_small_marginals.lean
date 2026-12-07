-- Prove2me | Theorems.hex_12.hex_ac.Thm_Kyprianou_Ch10_Bridges_ae_infinite_occupation_of_small_marginals
-- name    : Kyprianou.Ch10.Bridges.ae_infinite_occupation_of_small_marginals
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T20:00:42.684057+00:00
-- url     : https://prove2.me/theorems/12ac6875-9997-5c70-a758-e2172f86fa5f
-- title:
--   Uniform small-population bounds force almost surely infinite occupation
-- statement:
--   A bounded-occupation event of positive mass contradicts a time-window bound with a sufficiently small threshold and large horizon.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false

/-- If the mass is uniformly unlikely to be small, paths with bounded
total occupation are rare on long time windows. -/

theorem Kyprianou.Ch10.Bridges.ae_infinite_occupation_of_small_marginals
    {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (f : ℝ × Ω → ℝ≥0∞) (hf : Measurable f)
    (x : ℝ) (hx : 0 < x)
    (hSmall : ∀ (t ε : ℝ), 0 ≤ t → 0 < ε →
      Q {w | f (t,w) ≤ ENNReal.ofReal ε} ≤ ENNReal.ofReal (ε/x)) :
    ∀ᵐ w ∂Q, (∫⁻ t in Ici (0 : ℝ), f (t,w)) = ⊤ := by sorry
