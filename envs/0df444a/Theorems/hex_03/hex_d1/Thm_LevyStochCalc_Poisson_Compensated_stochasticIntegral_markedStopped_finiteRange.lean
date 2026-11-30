-- Prove2me | Theorems.hex_03.hex_d1.Thm_LevyStochCalc_Poisson_Compensated_stochasticIntegral_markedStopped_finiteRange
-- name    : LevyStochCalc.Poisson.Compensated.stochasticIntegral_markedStopped_finiteRange
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-20T21:56:15.798645+00:00
-- url     : https://prove2.me/theorems/03d11a6d-6fa0-4b1e-943b-1765baba082b
-- title:
--   stochasticIntegral markedStopped finiteRange
-- statement:
--   The source theorem `LevyStochCalc.Poisson.Compensated.stochasticIntegral_markedStopped_finiteRange` is extracted from `LevyStochCalc.Ito.CompensatedLocalityStopping`. The original Lean proposition is retained verbatim, and its proof is tracked separately for remote certification.
-- source:
--   https://github.com/cgarryZA/LevyStochCalc

import Theorems.hex_26.hex_7f.Thm_LevyStochCalc_Brownian_Ito_eventually_gridStop_lt
import Theorems.hex_0b.hex_9a.Thm_LevyStochCalc_Poisson_Compensated_measurable_markedStopped
import Theorems.hex_59.hex_67.Thm_LevyStochCalc_Poisson_Compensated_markedProgressivelyMeasurable_markedStopped
import Definitions.hex_93.hex_fc.Def_LevyStochCalc_Brownian_ItoIncrement_F000
import Definitions.hex_e5.hex_e7.Def_LevyStochCalc_Brownian_ItoOptionalStopping_F000
import Definitions.hex_6e.hex_4e.Def_LevyStochCalc_Ito_CompensatedLocalityStopping_F001
import Definitions.hex_2c.hex_61.Def_SourceProof_68dd6350f3aeefa2416beba6
import Definitions.hex_ef.hex_b8.Def_SourceProof_a108b20c3c7f7ed49b14b48f

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Optional stopping and locality of the compensated integral

On the window `(0, t]` the integrand cut off at a stopping time of finite range is the integrand
minus, for each value the stopping time takes before `t`, the piece it carries after that value,
so its integral is the integral minus the corresponding increments; a general stopping time is
the decreasing limit of its grid approximations, whose cut-off integrands converge in energy, and
the difference isometry squeezes the integrals, so two marked integrands agreeing up to — or
strictly before — a stopping time have the same compensated integral at every time the stopping
time has not reached.

## Main definitions

* `markedCutTerm τ φ c t` — the piece of `φ` on `(c, t]` that the cut at `τ = c` removes.

## Main statements

* `stochasticIntegral_markedStopped_finiteRange` — optional stopping at a stopping time of
  finite range.
* `stochasticIntegral_markedStopped_eq_of_le` — at a time the stopping time has not reached,
  cutting the integrand off at it changes nothing.
* `stochasticIntegral_congr_of_le`, `stochasticIntegral_congr_of_lt` — integrands agreeing up
  to (respectively, strictly before) a stopping time have the same integral at every time the
  stopping time has not reached.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace LevyStochCalc.Poisson.Compensated

open LevyStochCalc.Brownian.Ito (indIoc indIoc_le_one hitInd abs_hitInd_le_one measurable_hitInd
  stronglyMeasurable_hitInd gridStop gridPt isStoppingTime_gridStop le_gridStop gridPt_nonneg
  gridPt_lt_of_lt gridStop_finiteRange eventually_gridStop_lt sq_nnnorm_sub_le_two_mul)

universe u v

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}

section FiniteRange

variable (τ : Ω → WithTop ℝ) (φ : Ω → ℝ → E → ℝ)

variable {τ φ}

variable (N : PoissonRandomMeasure P ν) (hℱ : IsPoissonFiltration N ℱ)
  (hm : Measurable fun p : Ω × ℝ × E => φ p.1 p.2.1 p.2.2)
  (hp : LevyStochCalc.Probability.MarkedProgressivelyMeasurable ℱ φ)
  (hq : ∀ T : ℝ, 0 < T → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ e,
    (‖φ ω s e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P < ⊤)

include hℱ in

theorem _root_.LevyStochCalc.Poisson.Compensated.stochasticIntegral_markedStopped_finiteRange (hτ : IsStoppingTime ℱ τ)
    {t : ℝ} (ht : 0 < t) (J : Finset ℝ) (hJ0 : ∀ c ∈ J, 0 ≤ c) (hJt : ∀ c ∈ J, c < t)
    (hτJ : ∀ ω, (∃ c ∈ J, τ ω = ((c : ℝ) : WithTop ℝ))
      ∨ ((t : ℝ) : WithTop ℝ) ≤ τ ω) :
    stochasticIntegral N ℱ hℱ (markedStopped τ φ) (measurable_markedStopped hτ hm)
        (markedProgressivelyMeasurable_markedStopped hτ hp) (sq_int_global_markedStopped hq) t
      =ᵐ[P] fun ω => stochasticIntegral N ℱ hℱ φ hm hp hq t ω
        - ∑ c ∈ J, hitInd τ c ω * (stochasticIntegral N ℱ hℱ φ hm hp hq t ω
            - stochasticIntegral N ℱ hℱ φ hm hp hq c ω) := by sorry
