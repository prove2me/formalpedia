-- Prove2me | Theorems.hex_04.hex_e5.Thm_Kyprianou_Ch05_creepingPhiPositiveAllV1
-- name    : Kyprianou.Ch05.creepingPhiPositiveAllV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:54:36.481836+00:00
-- url     : https://prove2.me/theorems/04e5086f-f1b2-4779-9181-aafddd94e11f
-- title:
--   creepingPhiPositiveAllV1
-- statement:
--   For every positive Laplace argument the exponential deficit is integrable against the Levy measure and strictly positive on its positive support. Infinite activity gives strictly positive exponent.
-- source:
--   Kyprianou (2006), Chapter 5

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.creepingPhiPositiveAllV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (eta d : ℝ) (Pi : Measure ℝ) (Phi : ℝ → ℝ)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : ℝ), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) =
        Real.exp (-(t : ℝ) * (Phi theta - eta)))
    (hInfinite : Pi (Ioi (0 : ℝ)) = ⊤)
    (θ : ℝ) (hθ : 0 < θ) :
    0 < Phi θ := by sorry
