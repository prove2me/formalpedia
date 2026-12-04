-- Prove2me | Theorems.hex_10.hex_2a.Thm_stoppedBivariateSelectedCrossingAdmitsRawMeasurableEventV1
-- name    : stoppedBivariateSelectedCrossingAdmitsRawMeasurableEventV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T23:49:37.588541+00:00
-- url     : https://prove2.me/theorems/102a721a-2785-5b9c-a077-7d15b282d74c
-- title:
--   A measurable raw test for the selected crossing of a stopped bivariate ladder
-- statement:
--   For a positive level and four Borel mark sets, there is a measurable set of raw lifetime and stopped bivariate paths testing a selected strict crossing. On paths whose surviving, held-constant prefixes have the stated regularity and left coordinates, membership is equivalent to a selected strict crossing strictly before the lifetime.
-- source:
--   Kyprianou (2006), Exercise 7.5, measurable selected crossing of bivariate ladder processes.

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.LeftRightLim
import Theorems.hex_3d.hex_0e.Thm_measurableRealPairStrictCrossingCertificateV1
open Set Filter MeasureTheory
open scoped ENNReal NNReal
open Set Filter
open scoped NNReal Topology
open scoped NNReal Topology ENNReal
set_option autoImplicit false

theorem stoppedBivariateSelectedCrossingAdmitsRawMeasurableEventV1
    (x : ℝ) (hx : 0 < x) (T S B A : Set ℝ)
    (hT : MeasurableSet T) (hS : MeasurableSet S)
    (hB : MeasurableSet B) (hA : MeasurableSet A) :
    let Raw := WithTop NNReal × (NNReal → WithTop NNReal × WithTop NNReal)
    ∃ C : Set Raw, MeasurableSet C ∧
      ∀ (f g : NNReal → NNReal) (fl gl : NNReal → ℝ) (D : WithTop NNReal),
      let castF (s : NNReal) : ℝ := f s
      let castG (s : NNReal) : ℝ := g s
      let clipF (b s : NNReal) := castF (min s b)
      let clipG (b s : NNReal) := castG (min s b)
      let stopped (s : NNReal) : WithTop NNReal × WithTop NNReal :=
        if (s:WithTop NNReal) < D then (f s,g s) else (⊤,⊤)
      (∀ b : NNReal, (b:WithTop NNReal) < D →
        Monotone (clipF b) ∧ Monotone (clipG b) ∧ clipG b 0 = 0 ∧
        (∀ t, ContinuousWithinAt (clipF b) (Ici t) t) ∧
        (∀ t, ContinuousWithinAt (clipG b) (Ici t) t) ∧
        (∀ s : NNReal, 0 < s → s ≤ b →
          Function.leftLim (clipF b) s = fl s ∧ Function.leftLim (clipG b) s = gl s)) →
      ((D,stopped) ∈ C ↔ ∃ s : NNReal, 0 < s ∧ (s:WithTop NNReal) < D ∧
        (∀ r < s, castG r ≤ x) ∧ x < castG s ∧ gl s ∈ Icc 0 x ∧
        castG s-x ∈ A ∧ x-gl s ∈ B ∧ castF s-fl s ∈ T ∧ fl s ∈ S) := by
  sorry
