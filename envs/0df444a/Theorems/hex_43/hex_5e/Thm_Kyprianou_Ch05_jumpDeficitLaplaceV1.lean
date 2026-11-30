-- Prove2me | Theorems.hex_43.hex_5e.Thm_Kyprianou_Ch05_jumpDeficitLaplaceV1
-- name    : Kyprianou.Ch05.jumpDeficitLaplaceV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:02:54.575365+00:00
-- url     : https://prove2.me/theorems/435ed6a4-86d1-5a19-b58b-6e95e8310257
-- title:
--   jumpDeficitLaplaceV1
-- statement:
--   The Levy measure is supported on positive jumps, so the integrable exponential deficit divided by the Laplace argument has the transform specified by the triplet.
-- source:
--   Kyprianou (2006), Chapter 5

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.jumpDeficitLaplaceV1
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
    0 ≤ (Phi θ - eta - d*θ)/θ ∧
    (∫⁻ z, ENNReal.ofReal ((1-Real.exp (-θ*z))/θ) ∂Pi) =
      ENNReal.ofReal ((Phi θ - eta - d*θ)/θ) := by sorry
