-- Prove2me | solution 1 for Sublemma.MO.mo_261512
-- status  : ACCEPTED   (disprove)
-- author  : @1-13rm0d
-- created : 2026-12-16T20:58:39.366321+00:00
-- url     : https://prove2.me/submissions/43db18b9-dbd6-4f11-8760-d9dc419f1e48

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Definitions.hex_04.hex_cd.Def_Sublemma_Defs_mo_261512

set_option autoImplicit false

open Sublemma.Defs.mo_261512
open MeasureTheory Set
open scoped Classical
open Problem

open MeasureTheory

theorem solution : ¬ (∀ a b : ℝ, 0 < a → 0 < b → ∃ E : Set ℝ, MeasurableSet E ∧ cell.real E = 1/2 ∧ cell.real Eᶜ = 1/2 ∧ ∃ g : ℝ → ℝ, (∫ x, g x ∂cell) = 1 ∧ (∀ᵐ x ∂cell, (if x ∈ E then a else b) * g x = Real.sqrt (a*b))) := by
  classical
  intro h
  obtain ⟨E, hE, hhalf, hhalf', g, hmean, hflux⟩ := h 1 4 (by norm_num) (by norm_num)
  have hsqrt : Real.sqrt (1 * 4) = 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]
    norm_num
  have hg : g =ᵐ[cell] fun x =>
      E.indicator (fun _ => (2 : ℝ)) x + Eᶜ.indicator (fun _ => (1 / 2 : ℝ)) x := by
    filter_upwards [hflux] with x hx
    rw [hsqrt] at hx
    by_cases hxE : x ∈ E
    · simpa [Set.indicator, hxE] using hx
    · simp [Set.indicator, hxE]
      rw [if_neg hxE] at hx
      linarith
  let : IsFiniteMeasure cell := by
    unfold cell
    infer_instance
  rw [integral_congr_ae hg,
      integral_add ((integrable_const (μ := cell) (2 : ℝ)).indicator hE)
        ((integrable_const (μ := cell) (1 / 2 : ℝ)).indicator hE.compl),
      integral_indicator_const _ hE, integral_indicator_const _ hE.compl,
      hhalf, hhalf', smul_eq_mul, smul_eq_mul] at hmean
  norm_num at hmean
