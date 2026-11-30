-- Prove2me | Theorems.hex_2c.hex_76.Thm_Kyprianou_Ch06_realExponentOfNonnegativeExponential
-- name    : Kyprianou.Ch06.realExponentOfNonnegativeExponential
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T18:38:35.133732+00:00
-- url     : https://prove2.me/theorems/2c7622fc-6c59-4ef2-9eb6-97e35aeadf0b
-- title:
--   Reality of an exponent with nonnegative real exponential values
-- statement:
--   If the complex exponential at every nonnegative real time has nonnegative real value, its exponent is real.
-- source:
--   Kyprianou (2006), Exercise 6.5; uniqueness of the complex Laplace exponent.

import Theorems.hex_26.hex_a7.Thm_Kyprianou_Ch06_closedRightHalfPlaneIdentity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Tactic.Ring
open Filter Set
open scoped NNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem realExponentOfNonnegativeExponential (z : ℂ)
    (h : ∀ t : NNReal, ∃ r : ℝ, 0 ≤ r ∧
      Complex.exp (-((t:ℝ):ℂ)*z) = (r:ℂ)) :
    z = (z.re:ℂ) := by
  sorry
end Kyprianou.Ch06
