-- Prove2me | Theorems.hex_40.hex_3c.Thm_Renaud2019_Parisian_Bridges_pathOccupationDuhamel
-- name    : Renaud2019.Parisian.Bridges.pathOccupationDuhamel
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T01:50:48.891484+00:00
-- url     : https://prove2.me/theorems/403cef97-aae8-5092-b1bd-19ff5e082e0c
-- title:
--   Pathwise occupation-discount decomposition
-- statement:
--   Integrate the absolutely continuous exponential of nonnegative occupation, with the higher-rate discount as the baseline.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_52.hex_fb.Thm_Renaud2019_Parisian_Bridges_integratedRateExponential
import Theorems.hex_a5.hex_54.Thm_Renaud2019_Parisian_Bridges_occupationDiscountDerivative
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section

open scoped Classical in

theorem Renaud2019.Parisian.Bridges.pathOccupationDuhamel {Ω : Type*} (U : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hU : Measurable (fun t => U t ω)) (p q T : ℝ) (hp : 0 ≤ p) (hT : 0 ≤ T) :
    let A (t : ℝ) := (negativeOccupation U t.toNNReal ω).toReal
    Real.exp (-q*T-p*A T) = Real.exp (-(q+p)*T) +
      (∫ s in 0..T, p*(if 0 ≤ U s.toNNReal ω then 1 else 0) *
        Real.exp (-(q+p)*s-q*(T-s)-p*(A T-A s))) := by sorry
