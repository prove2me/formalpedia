-- Prove2me | solution 1 for LevyStochCalc.Brownian.Ito.abs_trigDriftCell_le
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:04:07.561884+00:00
-- url     : https://prove2.me/submissions/79deae55-e022-443b-83d8-2be595feef03

import Definitions.hex_5b.hex_82.Def_SourceProof_943c9ef24e577f5c6b238b25

import Definitions.hex_1b.hex_f9.Def_LevyStochCalc_Brownian_CellCharacter_F000

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# The trigonometric functions of a Brownian increment are Itô processes

For a continuous version `X` of `∫ 1_{(a,b]} dW`, Itô's formula for the scaled cosine and sine
says that `cos (l X)` and `sin (l X)` are themselves Itô processes: their integrands are
`∓ l sin (l X) 1_{(a,b]}` and `± l cos (l X) 1_{(a,b]}` and their drifts are
`−(l²/2) cos (l X) 1_{(a,b]}²` and `−(l²/2) sin (l X) 1_{(a,b]}²`, with initial value `1` and `0`.
-/

namespace LevyStochCalc.Brownian.Ito

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

section Version

variable {P : Measure Ω} [IsProbabilityMeasure P] {W : LevyStochCalc.Brownian.BrownianMotion P}
  {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {hℱ : IsBrownianFiltration W ℱ}
  {a b : ℝ}
  {hm : Measurable (Function.uncurry (indIoc Ω a b))}
  {hp : Probability.ProgressivelyMeasurable ℱ (indIoc Ω a b)}
  {hq : ∀ T, 0 < T → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T,
    (‖indIoc Ω a b ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤}
  {X : ℝ → Ω → ℝ}

theorem _root_.solution (l : ℝ) {g : ℝ → ℝ} {M : ℝ} (hg : ∀ x, |g x| ≤ M) (hM0 : 0 ≤ M)
    (X : ℝ → Ω → ℝ) (a b : ℝ) (ω : Ω) (s : ℝ) :
    |trigDriftCell l g X a b ω s| ≤ 1 / 2 * (l ^ 2 * M) := by
  first
  | exact Prove2MeSourceProof.h_943c9ef24e577f5c6b238b25
  | apply Prove2MeSourceProof.h_943c9ef24e577f5c6b238b25 <;> assumption

