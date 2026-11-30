-- Prove2me | Theorems.hex_15.hex_a4.Thm_Kyprianou_Ch05_charFunCosSinNormSqV1
-- name    : Kyprianou.Ch05.charFunCosSinNormSqV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T19:04:18.544533+00:00
-- url     : https://prove2.me/theorems/15a40ac1-250a-462e-8b49-cc9bd27e24c8
-- title:
--   Squared characteristic function norm as squared cosine and sine means
-- statement:
--   Apply the real and imaginary projection identities to the integrable characteristic-function kernel and use the complex norm-square identity.
-- source:
--   Kyprianou (2006), Exercise 5.9; characteristic-function Wiener argument.

import Mathlib
import Definitions.hex_80.hex_55.Def_LeanLevy_Levy_LevyKhintchine
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch05.charFunCosSinNormSqV1
    (μ : Measure ℝ) [IsFiniteMeasure μ] (u : ℝ) :
    (∫ z, Real.cos (u * z) ∂μ)^2 +
      (∫ z, Real.sin (u * z) ∂μ)^2 = ‖charFun μ u‖^2 := by sorry
