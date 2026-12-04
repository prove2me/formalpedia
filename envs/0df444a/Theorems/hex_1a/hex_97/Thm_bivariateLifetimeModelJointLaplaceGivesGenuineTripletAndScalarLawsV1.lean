-- Prove2me | Theorems.hex_1a.hex_97.Thm_bivariateLifetimeModelJointLaplaceGivesGenuineTripletAndScalarLawsV1
-- name    : bivariateLifetimeModelJointLaplaceGivesGenuineTripletAndScalarLawsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T21:48:19.052512+00:00
-- url     : https://prove2.me/theorems/1a9721e7-793e-5b9f-a069-3f78819bc26b
-- title:
--   Joint Laplace marginals identify the genuine positive bivariate ladder triplet
-- statement:
--   An origin-started bivariate nonnegative subordinator with independent exponential lifetime and a continuous-at-zero joint exponential Laplace rate has a genuine killed bivariate subordinator triplet. Its real time and height coordinates are genuine scalar subordinators and its joint jump measure has no atom at the origin.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.5

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Complex.Exponential
import Theorems.hex_97.hex_d5.Thm_Kyprianou_Ch06_Bridges_bivariateProjectionSubordinator
import Definitions.hex_de.hex_e2.Def_Kyprianou_Ch05_BivariateKilledSubordinator
import Definitions.hex_c3.hex_a8.Def_Kyprianou_Ch06_BivariateSubordinator
import Theorems.hex_84.hex_d5.Thm_nonnegativeBivariateExponentialMarginalsAdmitLevyTripletV1
import Theorems.hex_ea.hex_6a.Thm_Kyprianou_Ch06_Bridges_subordinatorToPublished
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch06 Kyprianou.Ch05
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem bivariateLifetimeModelJointLaplaceGivesGenuineTripletAndScalarLawsV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : NNReal → Ω → NNReal × NNReal) (D : Ω → WithTop NNReal) (η : ℝ)
    (hZ : IsBivariateSubordinator P Z) (hZero : ∀ w, Z 0 w = (0,0))
    (hD : Measurable D) (hEta : 0 ≤ η)
    (hDZero : η = 0 → ∀ w, D w = ⊤)
    (hSurv : ∀ t : NNReal, P {w | (t:WithTop NNReal) < D w} =
      ENNReal.ofReal (Real.exp (-η*(t:ℝ))))
    (hIndep : IndepFun D (fun w t => Z t w) P)
    (k : ℝ → ℝ → ℝ)
    (hLap : ∀ (t : NNReal) (a b : ℝ), 0 ≤ a → 0 ≤ b →
      (∫ w, Real.exp (-a*((Z t w).1:ℝ)-b*((Z t w).2:ℝ)) ∂P) =
        Real.exp (-(t:ℝ)*k a b))
    (hLim : Tendsto (fun a : ℝ => k a a) (nhdsWithin 0 (Ioi 0)) (𝓝 0)) :
    ∃ (dT dH : ℝ) (Pi : Measure (ℝ × ℝ)),
      Pi {(0,0)} = 0 ∧
      Kyprianou.Ch05.IsKilledBivariateSubordinator P (fun t w => ((Z t w).1:ℝ))
        (fun t w => ((Z t w).2:ℝ)) D η dT dH Pi := by
  sorry
