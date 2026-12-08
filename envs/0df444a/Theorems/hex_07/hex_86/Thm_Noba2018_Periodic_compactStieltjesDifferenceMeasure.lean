-- Prove2me | Theorems.hex_07.hex_86.Thm_Noba2018_Periodic_compactStieltjesDifferenceMeasure
-- name    : Noba2018.Periodic.compactStieltjesDifferenceMeasure
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:24:38.416843+00:00
-- url     : https://prove2.me/theorems/078621c3-c019-5bcc-beb2-0ba272c5bbb7
-- title:
--   Compact stieltjes difference measure
-- statement:
--   Push the compact Stieltjes measure into the positive real frequency representation.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic
import Theorems.hex_71.hex_73.Thm_Noba2018_Periodic_stieltjesDifferenceKernel

open Noba2018.Periodic

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
set_option autoImplicit false

/-- Pushing the compact Stieltjes measure forward by `(1-u)/u` gives the finite
positive-frequency resolvent measure for its divided difference. -/

theorem Noba2018.Periodic.compactStieltjesDifferenceMeasure {A : Type*} [MeasurableSpace A] (ν : Measure A) [IsFiniteMeasure ν]
    (u : A → ℝ) (hu : Measurable u) (huI : ∀ a, u a ∈ Icc (0:ℝ) 1)
    (hNo : ν {a | u a = 1} = 0)
    (R : ℝ → ℝ) (c α : ℝ) (hα : 0 < α)
    (hR : ∀ s > 0, R s = c + ∫ a, (1+(s-1)*u a)⁻¹ ∂ν) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ (Iic 0) = 0 ∧
      ∀ s > 0, s ≠ α →
        (R s-R α)/(s-α) = -(∫ t in Ioi (0 : ℝ), (s+t)⁻¹ ∂μ) := by sorry
