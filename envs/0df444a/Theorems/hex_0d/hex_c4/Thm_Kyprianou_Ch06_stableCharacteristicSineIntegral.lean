-- Prove2me | Theorems.hex_0d.hex_c4.Thm_Kyprianou_Ch06_stableCharacteristicSineIntegral
-- name    : Kyprianou.Ch06.stableCharacteristicSineIntegral
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T23:57:06.011107+00:00
-- url     : https://prove2.me/theorems/0dc40173-41a2-5630-a8a0-0bd4c935f190
-- title:
--   Stable characteristic function decays and its sine integral is pi/alpha minus pi/2
-- statement:
--   Stable characteristic function decays and its sine integral is pi/alpha minus pi/2
-- source:
--   Kyprianou (2006), Exercise 6.6, p.176 and worked solution p.332; characteristic-function inversion and complex Frullani integral.

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem stableCharacteristicSineIntegral
    (alpha : ℝ) (hAlpha : 1 < alpha ∧ alpha < 2) :
    let f : ℝ → ℂ := fun t => Complex.exp (((t : ℂ) * Complex.I) ^ (alpha : ℂ))
    Tendsto f atTop (nhds 0) ∧
    IntegrableOn (fun t : ℝ => (f t).im / t) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), (f t).im / t) = Real.pi / alpha - Real.pi / 2 := by
  sorry
end Kyprianou.Ch06
