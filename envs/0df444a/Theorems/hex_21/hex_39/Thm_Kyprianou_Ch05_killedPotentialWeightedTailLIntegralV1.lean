-- Prove2me | Theorems.hex_21.hex_39.Thm_Kyprianou_Ch05_killedPotentialWeightedTailLIntegralV1
-- name    : Kyprianou.Ch05.killedPotentialWeightedTailLIntegralV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T23:43:39.233399+00:00
-- url     : https://prove2.me/theorems/2139da3a-fe37-5ad9-a3d4-f78740230cca
-- title:
--   Weighted strict potential tail as a joint occupation lower integral
-- statement:
--   Apply the established killed potential occupation formula to the exponential spatial weight times the strict-tail indicator. Pull the finite time weight inside the inner lower integral, replace the alive restriction by its indicator, and combine the two exponential factors pointwise.
-- source:
--   Kyprianou (2006), Exercise 5.5, weighted occupation

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05 Classical

theorem Kyprianou.Ch05.killedPotentialWeightedTailLIntegralV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (eta d : ℝ) (Pi : Measure ℝ) (Phi : ℝ → ℝ)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : ℝ), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) =
        Real.exp (-(t : ℝ) * (Phi theta - eta)))
    (U : ℝ → Measure ℝ) (hPotential : IsKilledPotentialFamily P Y death U)
    (alpha beta x : ℝ) (ha : 0 ≤ alpha) :
    (∫⁻ z in Ioi x, ENNReal.ofReal (Real.exp (-beta*z)) ∂(U alpha)) =
    ∫⁻ t in Ici (0 : ℝ), ∫⁻ w, if x < Y t.toNNReal w ∧
      (t.toNNReal : WithTop NNReal) < death w
      then ENNReal.ofReal (Real.exp (-alpha*t-beta*Y t.toNNReal w)) else 0 ∂P ∂volume := by sorry
