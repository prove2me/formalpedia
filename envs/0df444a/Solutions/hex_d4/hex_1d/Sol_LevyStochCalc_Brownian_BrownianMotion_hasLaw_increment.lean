-- Prove2me | solution 1 for LevyStochCalc.Brownian.BrownianMotion.hasLaw_increment
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:35:07.36914+00:00
-- url     : https://prove2.me/submissions/52960eb5-af27-4d4f-a21b-44fe3a3ac9d1

import Definitions.hex_0d.hex_77.Def_SourceProof_51f09268151a2e0d175471a2

import Definitions.hex_f1.hex_22.Def_LevyStochCalc_Brownian_MathlibBridge_F000

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Brownian motion in the sense of Mathlib

A `BrownianMotion P` in the sense of `LevyStochCalc.Brownian.Construction`, restricted along the
coercion `ℝ≥0 → ℝ`, is a Brownian motion in the sense of `ProbabilityTheory.IsBrownianReal`: its
value at time `t` has law `gaussianReal 0 t`, its increments along a monotone tuple are mutually
independent, and its paths are almost surely continuous. Mutual independence of the increments
comes from the σ-algebra field `BrownianMotion.joint_increment_independent` through
`iIndep_of_indep_biSup_lt`, a chain criterion for mutual independence of a family of σ-algebras
indexed by a linear order.

## Main statements

* `iIndep_of_indep_biSup_lt` — a family of σ-algebras indexed by a linear order is mutually
  independent as soon as each member is independent of the supremum of its predecessors.
* `BrownianMotion.hasLaw_eval`, `BrownianMotion.hasLaw_increment` — the marginal laws.
* `BrownianMotion.hasIndepIncrements` — mutual independence of the increments.
* `BrownianMotion.isPreBrownianReal`, `BrownianMotion.isBrownianReal`,
  `BrownianMotion.isGaussianProcess` — the Mathlib predicates.
* `BrownianMotion.ofIsPreBrownianReal_w_ae_eq` — the round trip through
  `BrownianMotion.ofIsPreBrownianReal` recovers the paths at nonnegative times.
-/

namespace LevyStochCalc.Brownian

open MeasureTheory ProbabilityTheory
open scoped NNReal

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

namespace BrownianMotion

theorem _root_.solution (W : BrownianMotion P) (s t : ℝ≥0) (hst : s ≤ t) :
    HasLaw (fun ω ↦ W.W (t : ℝ) ω - W.W (s : ℝ) ω) (gaussianReal 0 (t - s)) P := by
  first
  | exact Prove2MeSourceProof.h_51f09268151a2e0d175471a2
  | apply Prove2MeSourceProof.h_51f09268151a2e0d175471a2 <;> assumption

