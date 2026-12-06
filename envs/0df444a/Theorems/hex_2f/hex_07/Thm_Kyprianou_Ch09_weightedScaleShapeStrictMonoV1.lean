-- Prove2me | Theorems.hex_2f.hex_07.Thm_Kyprianou_Ch09_weightedScaleShapeStrictMonoV1
-- name    : Kyprianou.Ch09.weightedScaleShapeStrictMonoV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T18:42:49.075345+00:00
-- url     : https://prove2.me/theorems/2f075769-ca1b-5bbb-8a09-9dc345fcf461
-- title:
--   Strict monotonicity of the Laplace-normalised scale profile
-- statement:
--   The exponentially scaled complementary integral of W is strictly increasing when the discounted tails of W strictly exceed the discounted value at each positive boundary.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set
open scoped Topology
set_option autoImplicit false

theorem Kyprianou.Ch09.weightedScaleShapeStrictMonoV1 (p : ℝ) (W : ℝ → ℝ) (hp : 0 < p)
    (hneg : ∀ y < 0, W y = 0)
    (hc : ContinuousOn W (Ici 0))
    (hi : IntegrableOn (fun y : ℝ => Real.exp (-y) * W y) (Ioi 0))
    (hmass : (∫ y in Ioi (0 : ℝ), Real.exp (-y) * W y) = p⁻¹)
    (htail : ∀ t > 0, Real.exp (-t) * W t <
      ∫ y in Ioi t, Real.exp (-y) * W y) :
    StrictMono (fun t : ℝ => Real.exp t *
      (1 - p * ∫ y in (0 : ℝ)..t, Real.exp (-y) * W y)) := by sorry
