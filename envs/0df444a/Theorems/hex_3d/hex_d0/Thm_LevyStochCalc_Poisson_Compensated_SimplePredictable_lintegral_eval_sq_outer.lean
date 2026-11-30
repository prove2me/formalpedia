-- Prove2me | Theorems.hex_3d.hex_d0.Thm_LevyStochCalc_Poisson_Compensated_SimplePredictable_lintegral_eval_sq_outer
-- name    : LevyStochCalc.Poisson.Compensated.SimplePredictable.lintegral_eval_sq_outer
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-19T12:31:19.698322+00:00
-- url     : https://prove2.me/theorems/3dd0eefc-0485-4453-aa8f-0951b633c877
-- title:
--   lintegral eval sq outer
-- statement:
--   The source theorem `LevyStochCalc.Poisson.Compensated.SimplePredictable.lintegral_eval_sq_outer` is extracted from `LevyStochCalc.Poisson.CompensatedSimple`. The original Lean proposition is retained verbatim, and its proof is tracked separately for remote certification.
-- source:
--   https://github.com/cgarryZA/LevyStochCalc

import Definitions.hex_4b.hex_24.Def_LevyStochCalc_Poisson_CompensatedSimple_F003

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Compensated Poisson integral: simple predictable integrands

The simple predictable integrands `φ = ∑_i ξ_i · 1_{(t_i, t_{i+1}] × A_i}` and
their integral `simpleIntegral` against the compensated Poisson measure
`Ñ(dt, de) := N(dt, de) − ν(de) dt`, with the indicator/rectangle bookkeeping
lemmas. The moment identities are in `Poisson/CompensatedMoments.lean`; the
L²-isometry in `Poisson/CompensatedIsometry.lean`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace LevyStochCalc.Poisson.Compensated

universe u v

variable {Ω : Type u} [MeasurableSpace Ω]
variable {E : Type v} [MeasurableSpace E]

theorem _root_.LevyStochCalc.Poisson.Compensated.SimplePredictable.lintegral_eval_sq_outer
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure E} [SigmaFinite ν] {T : ℝ}
    (φ : SimplePredictable Ω E ν T) :
    ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ e,
        (‖φ.eval s e ω‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P
      = ∑ i : Fin φ.N,
        LevyStochCalc.Poisson.referenceIntensity ν (φ.fullRect i) *
        ∫⁻ ω, (‖φ.ξ i ω‖₊ : ℝ≥0∞) ^ 2 ∂P := by sorry
