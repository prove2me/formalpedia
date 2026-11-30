-- Prove2me | solution 1 for LevyStochCalc.Poisson.integral_compensatedProfile_mul
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:23:55.248143+00:00
-- url     : https://prove2.me/submissions/0053baa8-a4b2-40a1-b6d1-24b2f6bd4ce2

import Definitions.hex_24.hex_76.Def_SourceProof_b99d59281a5160eb28e462a1

import Definitions.hex_48.hex_2c.Def_LevyStochCalc_Poisson_CompensatedProfileMoments_F000

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# First and second moments of the compensated integral of a mark profile

The compensated integral of a simple mark profile over a step is a linear combination of
compensated counts, each of mean zero, and the `L²(P)` pairing of two such integrals over a
common step is the step length times the `L²(ν)` pairing of their mark functions. Both
identities pass to the `L²` limits that define the compensated integral of a square-integrable
mark profile: over the step `(a, b]` the mean of `J(f)` vanishes and

  `E[J(f) J(g)] = (b − a) ∫ f g dν`,   `E[J(f)²] = (b − a) ∫ f² dν`.

## Main statements

* `LevyStochCalc.Poisson.SimpleProfile.integral_stepIntegral` — the mean of the compensated
  step integral of a simple mark profile.
* `LevyStochCalc.Poisson.integral_compensatedProfile` — the mean of the compensated integral of
  a square-integrable mark profile over a step.
* `LevyStochCalc.Poisson.integral_compensatedProfile_mul` — the `L²(P)` pairing of the
  compensated integrals of two square-integrable mark profiles over a common step.
* `LevyStochCalc.Poisson.integral_compensatedProfile_sq` — the second moment of the compensated
  integral of a square-integrable mark profile over a step.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace LevyStochCalc.Poisson

universe u v

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]

/-! ### Passing an `L²` pairing to the limit -/

/-! ### The mean -/

/-! ### The second moments -/

theorem _root_.solution (N : PoissonRandomMeasure P ν) {f g : E → ℝ}
    (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ ω, compensatedProfile N f a b ω * compensatedProfile N g a b ω ∂P
      = (b - a) * ∫ e, f e * g e ∂ν := by
  first
  | exact Prove2MeSourceProof.h_b99d59281a5160eb28e462a1
  | apply Prove2MeSourceProof.h_b99d59281a5160eb28e462a1 <;> assumption

