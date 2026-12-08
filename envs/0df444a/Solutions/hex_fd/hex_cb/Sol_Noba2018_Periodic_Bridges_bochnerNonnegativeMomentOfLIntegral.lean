-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.bochnerNonnegativeMomentOfLIntegral
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:34:00.281297+00:00
-- url     : https://prove2.me/submissions/ff08d6ab-ec98-43fe-a6cf-28e6ee6ca302

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
open MeasureTheory
open scoped ENNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : Ω → ℝ) (hMea : Measurable F) (hNon : ∀ᵐ w ∂μ, 0 ≤ F w)
    (m : ℝ) (hm : 0 ≤ m)
    (hLin : (∫⁻ w, ENNReal.ofReal (F w) ∂μ) = ENNReal.ofReal m) :
    Integrable F μ ∧ ∫ w, F w ∂μ = m := by
  have hI : Integrable F μ := ⟨hMea.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hNon).mpr (by rw [hLin]; exact ENNReal.ofReal_lt_top)⟩
  refine ⟨hI,?_⟩
  have h := congrArg ENNReal.toReal ((ofReal_integral_eq_lintegral_ofReal hI hNon).trans hLin)
  simpa only [ENNReal.toReal_ofReal (integral_nonneg_of_ae hNon),ENNReal.toReal_ofReal hm] using h
