-- Prove2me | solution 1 for Kyprianou.Ch05.unkilledExponentSecondDifferenceV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:39:22.88928+00:00
-- url     : https://prove2.me/submissions/088ddd47-22dd-4588-9a75-b5214cc4a8ea

import Theorems.hex_af.hex_31.Thm_Kyprianou_Ch05_positiveLevyDeficitIntegrable
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

/-- Second difference of an unkilled Laplace exponent as an integrated squared deficit. -/
theorem solution (d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (h : IsKilledLaplaceTriplet 0 d Pi Phi) (s : Real) (hs : 0 < s) :
    2 * Phi s - Phi (2*s) =
      ∫ v in Ioi (0 : Real), (1-Real.exp (-s*v))^2 ∂Pi := by
  have hi := positiveLevyDeficitIntegrable Pi h.2.2.2.1 s hs
  have hj := positiveLevyDeficitIntegrable Pi h.2.2.2.1 (2*s) (by positivity)
  rw [h.2.2.2.2 s hs.le, h.2.2.2.2 (2*s) (by positivity)]
  simp only [zero_add]
  rw [show 2*(d*s + ∫ v in Ioi (0 : Real), (1-Real.exp (-s*v)) ∂Pi) -
    (d*(2*s) + ∫ v in Ioi (0 : Real), (1-Real.exp (-(2*s)*v)) ∂Pi) =
    2*(∫ v in Ioi (0 : Real), (1-Real.exp (-s*v)) ∂Pi) -
      ∫ v in Ioi (0 : Real), (1-Real.exp (-(2*s)*v)) ∂Pi by ring]
  rw [← integral_const_mul, ← integral_sub (hi.const_mul 2) hj]
  apply integral_congr_ae
  filter_upwards with v
  rw [show -(2*s)*v = (-s*v)+(-s*v) by ring, Real.exp_add]
  ring
