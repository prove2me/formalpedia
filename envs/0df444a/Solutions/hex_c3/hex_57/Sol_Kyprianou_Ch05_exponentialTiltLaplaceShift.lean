-- Prove2me | solution 1 for Kyprianou.Ch05.exponentialTiltLaplaceShift
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T21:06:56.713087+00:00
-- url     : https://prove2.me/submissions/9bead93f-a9f2-45d5-b2e7-0263f42f6e5a

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
open MeasureTheory
open scoped ENNReal
open Kyprianou.Ch05
set_option autoImplicit false

/-- Exponential tilting translates the Laplace parameter. -/
theorem solution (U : Measure Real) (s theta : Real) :
    positiveLaplace (U.withDensity
      (fun z : Real => ENNReal.ofReal (Real.exp (-s*z)))) theta =
      positiveLaplace U (theta+s) := by
  unfold positiveLaplace
  rw [lintegral_withDensity_eq_lintegral_mul U (by fun_prop) (by fun_prop)]
  apply lintegral_congr
  intro z
  change ENNReal.ofReal (Real.exp (-s*z))*ENNReal.ofReal (Real.exp (-theta*z)) =
    ENNReal.ofReal (Real.exp (-(theta+s)*z))
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
  congr 2
  ring
