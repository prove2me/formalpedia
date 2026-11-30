-- Prove2me | Theorems.hex_2b.hex_02.Thm_Kyprianou_Ch04_finiteTailBandDataV1
-- name    : Kyprianou.Ch04.finiteTailBandDataV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T07:52:45.556799+00:00
-- url     : https://prove2.me/theorems/2b02710a-5f73-56ef-8b8f-65f7e954d1ae
-- title:
--   finiteTailBandDataV1
-- statement:
--   Positive finite cutoffs give integrable marks, square integrable marks and the quadratic tail budget.
-- source:
--   Kyprianou (2006), Exercise 4.5

import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
open MeasureTheory ProbabilityTheory Filter Set LevyStochCalc.Poisson
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch04.finiteTailBandDataV1 (ν : Measure ℝ) [SigmaFinite ν] (hν : IsLevyMeasure ν)
    (a b : ℝ) (ha : 0 < a) (hb : b < 1) :
    let B : Set ℝ := {x | a < |x| ∧ |x| ≤ b}
    MeasurableSet B ∧ ν B < ⊤ ∧ Integrable (fun x : ℝ => x) (ν.restrict B) ∧
      MemLp (fun x : ℝ => x) 2 (ν.restrict B) ∧
      (∫ x in B, x^2 ∂ν) ≤
        (∫⁻ z in {z : ℝ | |z| ≤ b}, ENNReal.ofReal (z^2) ∂ν).toReal := by
  sorry
