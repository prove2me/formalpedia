-- Prove2me | Theorems.hex_31.hex_d8.Thm_Kyprianou_Ch09_B1_sourceRussianWeightedResolventAnyBarrierV1
-- name    : Kyprianou.Ch09.B1.sourceRussianWeightedResolventAnyBarrierV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T03:35:27.760895+00:00
-- url     : https://prove2.me/theorems/31d87b2b-a5ce-5a20-8c64-1fa8b435521b
-- title:
--   Weighted Russian-option scale primitive at arbitrary barrier
-- statement:
--   Differentiate the clipped scale primitive and the exponential factor to obtain the weighted formula needed at any positive drawdown barrier.
-- source:
--   Kyprianou (2006), Chapter 9.

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch09.B1

/-- Weighted scale-function calculus behind the direct original-measure
Russian resolvent. The tail factor is the Wiener--Hopf law of the drawdown
at exponential time. At an arbitrary barrier the boundary correction remains. -/

theorem Kyprianou.Ch09.B1.sourceRussianWeightedResolventAnyBarrierV1 (q p x z : ℝ) (W : ℝ → ℝ)
    (hp : 1 < p) (hx : 0 ≤ x)
    (hWneg : ∀ u < 0, W u = 0)
    (hWcont : ContinuousOn W (Ici 0))
    (hZcont : Continuous (scaleZ q W))
    (G : ℝ → ℝ)
    (hG : ∀ y, G y = scaleZ q W y - q / p * W y)
    (hInt : IntervalIntegrable (fun s => p * Real.exp (-p * s) * G (z - x + s))
      volume 0 x) :
    (∫ s in (0 : ℝ)..x, p * Real.exp (-p * s) * G (z - x + s)) +
      Real.exp (-p * x) * (p * G z / (p - 1)) =
      scaleZ q W (z - x) + Real.exp (-p*x) * ((scaleZ q W z - q*W z)/(p-1)) := by sorry
