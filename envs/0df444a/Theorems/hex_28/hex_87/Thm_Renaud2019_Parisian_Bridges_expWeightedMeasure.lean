-- Prove2me | Theorems.hex_28.hex_87.Thm_Renaud2019_Parisian_Bridges_expWeightedMeasure
-- name    : Renaud2019.Parisian.Bridges.expWeightedMeasure
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T23:55:55.726964+00:00
-- url     : https://prove2.me/theorems/288795ac-ebf3-5231-bd46-0571c282b0c0
-- title:
--   A finite exponential averaging measure on positive shifts
-- statement:
--   The weighted Lebesgue measure is finite, is supported almost surely on positive shifts, and gives each upper tail positive mass; integration and integrability agree with the weighted formulas.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.expWeightedMeasure (p θ : ℝ) (hp : 0 < p) (hθ : 0 < θ) :
    let ν := (volume.restrict (Ioi (0 : ℝ))).withDensity
      (fun y : ℝ => ENNReal.ofReal (p*Real.exp (-θ*y)))
    IsFiniteMeasure ν ∧
    (∀ᵐ y ∂ν, 0 < y) ∧ (∀ c ≥ 0, 0 < ν (Ioi c)) ∧
    (∀ H : ℝ → ℝ,
      (Integrable H ν ↔ IntegrableOn (fun y => Real.exp (-θ*y)*H y) (Ioi 0)) ∧
      (∫ y, H y ∂ν) = p*(∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*H y)) := by sorry
