-- Prove2me | Theorems.hex_08.hex_04.Thm_quintupleHeightKernelReplaceThreeDensitiesV1
-- name    : quintupleHeightKernelReplaceThreeDensitiesV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T22:01:58.875745+00:00
-- url     : https://prove2.me/theorems/0804a9f3-2ff9-58f1-9c36-43b75914eba3
-- title:
--   Substitute three densities in the quintuple height jump kernel
-- statement:
--   Given the two renewal height densities and the positive-side Lévy density, the projected jump kernel integrates their product over the three translated measurable windows. Nonnegative ladder heights ensure that only the positive-side Lévy intensity is used.
-- source:
--   Doney and Kyprianou (2006), Example 7.

import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
open MeasureTheory Set Filter Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem quintupleHeightKernelReplaceThreeDensitiesV1
    (Pi : Measure ℝ) [SFinite Pi] (x : ℝ) (Au Av Ay : Set ℝ)
    (hu : MeasurableSet Au) (hv : MeasurableSet Av) (hy : MeasurableSet Ay)
    (p q j : ℝ → ENNReal) (hp : Measurable p) (hq : Measurable q) (hj : Measurable j)
    (hPi : Pi.restrict (Ioi 0) = (volume.restrict (Ioi (0:ℝ))).withDensity j) :
    let U := (volume.restrict (Ioi (0:ℝ))).withDensity p
    let D := (volume.restrict (Ioi (0:ℝ))).withDensity q
    (∫⁻ h : ℝ in Icc 0 x, (∫⁻ d : ℝ in Ici 0,
      (if x-h ∈ Ay ∧ x-h+d ∈ Av then
        Pi {z : ℝ | 0 < z-(x-h+d) ∧ z-(x-h+d) ∈ Au} else 0) ∂D) ∂U) =
    ∫⁻ h : ℝ in {h | x-h ∈ Ay}∩Icc 0 x,
      (∫⁻ d : ℝ in {d | x-h+d ∈ Av}∩Ici 0,
        (∫⁻ z : ℝ in {z | z-(x-h+d) ∈ Au} ∩ Ioi (x-h+d),
          p h * q d * j z ∂volume) ∂volume) ∂volume := by sorry
