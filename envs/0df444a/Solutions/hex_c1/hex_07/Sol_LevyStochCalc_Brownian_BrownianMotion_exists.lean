-- Prove2me | solution 1 for LevyStochCalc.Brownian.BrownianMotion.exists
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:35:12.152818+00:00
-- url     : https://prove2.me/submissions/ffaee66b-c589-4343-bde3-81fb1be509a8

import Definitions.hex_58.hex_d2.Def_SourceProof_c83c751666c401b491a738db

import Definitions.hex_54.hex_36.Def_LevyStochCalc_Brownian_Existence_F000

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Brownian motion from a pre-Brownian process

A process `X : ℝ≥0 → Ω → ℝ` with the finite-dimensional laws of Brownian motion
(`ProbabilityTheory.IsPreBrownianReal`), measurable marginals and continuous paths yields a
`BrownianMotion P` in the sense of `LevyStochCalc.Brownian.Construction`: extend to real time by
`t ↦ X (t⁺) − X 0`, which vanishes at non-positive times and is re-centred at the origin. The weak
Markov property `ProbabilityTheory.IsPreBrownianReal.indepFun_shift` supplies the σ-algebra
independence of the past from a future increment.

## Main statements

* `BrownianMotion.ofIsPreBrownianReal` — the construction.
* `BrownianMotion.exists` — existence, from the canonical Brownian motion `brownian` on
  `gaussianLimit`, lifted to an arbitrary universe.
-/

namespace LevyStochCalc.Brownian

open MeasureTheory ProbabilityTheory
open scoped NNReal

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem _root_.solution :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P), Nonempty (BrownianMotion P) := by
  first
  | exact Prove2MeSourceProof.h_c83c751666c401b491a738db
  | apply Prove2MeSourceProof.h_c83c751666c401b491a738db <;> assumption

