-- Prove2me | Theorems.hex_38.hex_46.Thm_Kyprianou_Ch05_creepingPhiPositiveOfInfiniteActivityV1
-- name    : Kyprianou.Ch05.creepingPhiPositiveOfInfiniteActivityV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:02:09.918846+00:00
-- url     : https://prove2.me/theorems/3846553b-6c00-4c17-b52c-e3d318e02b03
-- title:
--   creepingPhiPositiveOfInfiniteActivityV1
-- statement:
--   Infinite activity gives positive measure to the support of the integrable positive exponential deficit. The triplet drift and killing terms are nonnegative.
-- source:
--   Kyprianou (2006), Chapter 5

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.creepingPhiPositiveOfInfiniteActivityV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (eta d : ℝ) (Pi : Measure ℝ) (Phi : ℝ → ℝ)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : ℝ), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) =
        Real.exp (-(t : ℝ) * (Phi theta - eta)))
    (hInfinite : Pi (Ioi (0 : ℝ)) = ⊤) :
    0 < Phi 1 := by sorry
