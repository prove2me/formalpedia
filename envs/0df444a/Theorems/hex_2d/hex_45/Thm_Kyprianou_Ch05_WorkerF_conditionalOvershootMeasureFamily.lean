-- Prove2me | Theorems.hex_2d.hex_45.Thm_Kyprianou_Ch05_WorkerF_conditionalOvershootMeasureFamily
-- name    : Kyprianou.Ch05.WorkerF.conditionalOvershootMeasureFamily
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T00:48:51.658156+00:00
-- url     : https://prove2.me/theorems/2d45b4e0-6225-46f7-ae60-c8e974546a65
-- title:
--   conditionalOvershootMeasureFamily
-- statement:
--   Represent the conditional overshoot law by a normalized restricted pushforward, with a harmless Dirac law at negative levels. Its mass, support, tails and Laplace transforms have the exact required identities.
-- source:
--   Kyprianou (2006), Exercise 5.8

import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Definitions.hex_35.hex_dc.Def_Kyprianou_Ch05_TailRatioClassL
import Mathlib.MeasureTheory.Measure.FiniteMeasure
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
open Kyprianou.Ch05
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.conditionalOvershootMeasureFamily
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : NNReal → Ω → ℝ) (death : Ω → WithTop NNReal) (eta : ℝ)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hp : ∀ x : ℝ, 0 ≤ x → 0 < (P {w | PassageFinite Y death x w}).toReal) :
    ∃ N : ℝ → FiniteMeasure ℝ,
      (∀ x, (N x).mass = 1) ∧
      (∀ x, (N x : Measure ℝ) (Iio 0) = 0) ∧
      (∀ x u : ℝ, 0 ≤ x →
        ((N x : Measure ℝ) (Ioi u)).toReal =
          (P {w | PassageFinite Y death x w ∧ u < passageOvershoot Y death x w}).toReal /
            (P {w | PassageFinite Y death x w}).toReal) ∧
      (∀ b x : ℝ, 0 ≤ b → 0 ≤ x →
        (∫⁻ z, ENNReal.ofReal (Real.exp (-b*z)) ∂(N x : Measure ℝ)) =
          ENNReal.ofReal (conditionalOvershootTransform P Y death b x)) := by
  sorry
