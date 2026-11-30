-- Prove2me | Theorems.hex_15.hex_cd.Thm_Kyprianou_Ch06_integrableOfGeometricGridTail
-- name    : Kyprianou.Ch06.integrableOfGeometricGridTail
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T21:30:05.256166+00:00
-- url     : https://prove2.me/theorems/15cd2ce8-3695-4506-aff4-64c8c9e39d15
-- title:
--   Geometric grid tails imply integrability
-- statement:
--   A measurable nonnegative finite random variable with a geometric bound on the strict tails at a positive grid is integrable.
-- source:
--   Kyprianou (2006), Chapter 6 killed ladder regeneration.

import Theorems.hex_15.hex_83.Thm_Kyprianou_Ch06_continuousClockFiniteHorizonGeometricTail
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem integrableOfGeometricGridTail {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : Omega → NNReal) (hY : Measurable Y)
    (a : NNReal) (ha : 0 < a) (rho : ENNReal) (hrho : rho < 1)
    (htail : ∀ n : ℕ, P {w | (n:NNReal)*a < Y w} ≤ rho^n) :
    Integrable (fun w => (Y w:ℝ)) P := by
  sorry
end Kyprianou.Ch06
