-- Prove2me | Theorems.hex_46.hex_b5.Thm_Noba2018_Periodic_levyExponentSplitAtMinusOne
-- name    : Noba2018.Periodic.levyExponentSplitAtMinusOne
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:59:29.390418+00:00
-- url     : https://prove2.me/theorems/46b53ce9-c734-5147-9060-7d3bfaf762ab
-- title:
--   levy Exponent Split At Minus One
-- statement:
--   levy Exponent Split At Minus One for the source periodic dividend profile or its scale function.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic
import Theorems.hex_27.hex_ba.Thm_AvramDividend_Classical_exp_compensated_jump_min_sq_bound

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

/-- Split the genuine generator truncation into square-integrable small
negative jumps and a finite large-jump measure. Gaussian and drift terms are
kept unchanged; no variation or complete-monotonicity hypothesis is needed. -/

theorem Noba2018.Periodic.levyExponentSplitAtMinusOne {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) :
    let S := Ioo (-1 : ℝ) 0
    let B := Iic (-1 : ℝ)
    IsFiniteMeasure (L.ν.restrict B) ∧ IntegrableOn (fun z : ℝ => z^2) S L.ν ∧
    ∀ s ≥ 0, L.ψ s = L.c*s+(L.σ^2/2)*s^2+
      (∫ z in S, Real.exp (s*z)-1-s*z ∂L.ν)+∫ z in B, Real.exp (s*z)-1 ∂L.ν := by sorry
