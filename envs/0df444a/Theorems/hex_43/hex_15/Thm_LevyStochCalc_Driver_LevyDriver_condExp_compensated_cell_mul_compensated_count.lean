-- Prove2me | Theorems.hex_43.hex_15.Thm_LevyStochCalc_Driver_LevyDriver_condExp_compensated_cell_mul_compensated_count
-- name    : LevyStochCalc.Driver.LevyDriver.condExp_compensated_cell_mul_compensated_count
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-20T22:01:06.606222+00:00
-- url     : https://prove2.me/theorems/43154726-149c-48f1-ac22-16a23a1f4218
-- title:
--   condExp compensated cell mul compensated count
-- statement:
--   The source theorem `LevyStochCalc.Driver.LevyDriver.condExp_compensated_cell_mul_compensated_count` is extracted from `LevyStochCalc.Driver.CellConditionalIsometryPoisson`. The original Lean proposition is retained verbatim, and its proof is tracked separately for remote certification.
-- source:
--   https://github.com/cgarryZA/LevyStochCalc

import Definitions.hex_be.hex_74.Def_LevyStochCalc_Driver_CellConditionalIsometryPoisson_F002

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Conditional cell isometries against the compensated Poisson random measure

Over a cell `(a, b]` with `0 ≤ a < b` and a mark set `A` of finite intensity, the increment of a
compensated integral across `(a, b]` pairs with the compensated count `Ñ((a, b] × A)` to the
integral of the integrand over the cell and over `A`, and the pairing survives conditioning at
the left endpoint. The compensated count is the compensated integral of the indicator integrand
of the rectangle `(a, b] × A`, restricting the integrand to the cell turns the increment into the
integral at the horizon `b`, a bounded weight measurable at `a` passes inside, and the horizon
isometry then evaluates the pairing.

## Main statements

* `stochasticIntegral_cellMarkIndicator_ae_eq` — the compensated count of `(a, b] × A` is the
  compensated integral of the indicator integrand of that rectangle.
* `condExp_compensated_cell_mul_compensated_count` — the conditional Itô–Lévy isometry over a
  cell, against the compensated count of `(a, b] × A`.
* `condExp_brownian_cell_mul_compensated_count_eq_zero` — a Brownian cell increment is
  conditionally orthogonal to the compensated count of `(a, b] × A`.

## References

* Karatzas and Shreve, *Brownian Motion and Stochastic Calculus*, 1991, §3.2.
* Applebaum, *Lévy Processes and Stochastic Calculus*, 2009, §4.2.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace LevyStochCalc.Driver

universe u v w

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] {d : ℕ}

namespace LevyDriver

open LevyStochCalc.Brownian.Ito (indIoc)

variable {D : LevyDriver.{u, v, w} P d ν} {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}

section CompensatedCell

variable {φ : Ω → ℝ → E → ℝ} {A : Set E}

theorem _root_.LevyStochCalc.Driver.LevyDriver.condExp_compensated_cell_mul_compensated_count
    (hℱN : Poisson.IsPoissonFiltration D.N ℱ)
    (hφm : Measurable fun p : Ω × ℝ × E => φ p.1 p.2.1 p.2.2)
    (hφp : Probability.MarkedProgressivelyMeasurable ℱ φ)
    (hφs : ∀ T : ℝ, 0 < T → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ e,
      (‖φ ω s e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P < ⊤)
    (hA : MeasurableSet A) (hAν : ν A ≠ ⊤) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    P[fun ω => (Poisson.Compensated.stochasticIntegral D.N ℱ hℱN φ hφm hφp hφs b ω
          - Poisson.Compensated.stochasticIntegral D.N ℱ hℱN φ hφm hφp hφs a ω)
        * D.N.compensated (Set.Ioc a b ×ˢ A) ω | ℱ a]
      =ᵐ[P] P[fun ω => ∫ s in Set.Ioc a b, ∫ e in A, φ ω s e ∂ν ∂volume | ℱ a] := by sorry
