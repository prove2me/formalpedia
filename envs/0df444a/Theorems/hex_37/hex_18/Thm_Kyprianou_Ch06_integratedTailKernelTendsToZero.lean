-- Prove2me | Theorems.hex_37.hex_18.Thm_Kyprianou_Ch06_integratedTailKernelTendsToZero
-- name    : Kyprianou.Ch06.integratedTailKernelTendsToZero
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T15:54:06.294457+00:00
-- url     : https://prove2.me/theorems/3718fff3-485b-468d-97d3-ee97eaadd74b
-- title:
--   Integrated tail Laplace kernel tends to zero
-- statement:
--   The integrated nonnegative tail kernel converges to zero as the positive Laplace parameter tends to zero, under the unit-parameter integrability condition.
-- source:
--   Kyprianou (2006), Exercise 6.5; integrated Levy tail.

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
open MeasureTheory Filter Set
open scoped Topology ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem integratedTailKernelTendsToZero (g : ℝ → ℝ) (hg : Measurable g) (hpos : ∀ t, 0 < t → 0 ≤ g t)
    (hi : IntegrableOn (fun t => (1-Real.exp (-t))*g t) (Ioi 0)) :
    Tendsto (fun q : ℝ => ∫ t in Ioi (0:ℝ), (1-Real.exp (-q*t))*g t)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  sorry
end Kyprianou.Ch06
