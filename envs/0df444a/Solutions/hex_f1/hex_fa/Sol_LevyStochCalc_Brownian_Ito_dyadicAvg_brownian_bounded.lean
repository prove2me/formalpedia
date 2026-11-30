-- Prove2me | solution 1 for LevyStochCalc.Brownian.Ito.dyadicAvg_brownian_bounded
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:30:45.660023+00:00
-- url     : https://prove2.me/submissions/4653c3e5-7d20-4716-8f98-626f0f5dab52

import Definitions.hex_83.hex_4b.Def_SourceProof_59dc14df6f6315a597b2c358

import Definitions.hex_c7.hex_30.Def_LevyStochCalc_Brownian_ItoDensityDyadicAverages_F001

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Truncation in `L²` and dyadic cell averages

Truncation of an `L²(Ω × [0,T])` integrand at level `M` together with the `L²` error it
incurs, the dyadic partition of `[0,T]`, the cell averages of an integrand over the
partition intervals, and the simple predictable process whose values on the `n`-th dyadic
grid are those averages.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
-- `open Classical` is avoided at file scope; explicit decidability is used.

namespace LevyStochCalc.Brownian.Ito

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

-- `omit` the unused `[MeasurableSpace Ω]` section variable (this lemma's
-- `g : Ω → ℝ → ℝ` does not need it).

omit [MeasurableSpace Ω] in

theorem _root_.solution     (T : ℝ) (hT : 0 < T) (g : Ω → ℝ → ℝ)
    (M : ℝ) (h_bound : ∀ ω s, |g ω s| ≤ M)
    (n : ℕ) (i : Fin (2 ^ n)) (ω : Ω) :
    |dyadicAvg_brownian (T := T) g n i ω| ≤ M := by
  first
  | exact Prove2MeSourceProof.h_59dc14df6f6315a597b2c358
  | apply Prove2MeSourceProof.h_59dc14df6f6315a597b2c358 <;> assumption

