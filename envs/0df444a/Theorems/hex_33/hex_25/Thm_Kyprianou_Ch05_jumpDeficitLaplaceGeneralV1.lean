-- Prove2me | Theorems.hex_33.hex_25.Thm_Kyprianou_Ch05_jumpDeficitLaplaceGeneralV1
-- name    : Kyprianou.Ch05.jumpDeficitLaplaceGeneralV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T00:47:31.786058+00:00
-- url     : https://prove2.me/theorems/3325a75d-0352-4ed0-b267-03ed34601db7
-- title:
--   jumpDeficitLaplaceGeneralV1
-- statement:
--   The exponential jump deficit is integrable by the Lévy integrability condition, independently of whether the jump intensity is finite.
-- source:
--   Kyprianou (2006), Exercise 5.5(iv), positive drift

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.jumpDeficitLaplaceGeneralV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (eta d : ℝ) (Pi : Measure ℝ) (Phi : ℝ → ℝ)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : ℝ), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) =
        Real.exp (-(t : ℝ) * (Phi theta - eta)))
    (θ : ℝ) (hθ : 0 < θ) :
    0 ≤ (Phi θ - eta - d*θ)/θ ∧
    (∫⁻ z, ENNReal.ofReal ((1-Real.exp (-θ*z))/θ) ∂Pi) =
      ENNReal.ofReal ((Phi θ - eta - d*θ)/θ) := by sorry
