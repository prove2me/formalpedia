-- Prove2me | solution 1 for LevyStochCalc.Probability.exists_predictable_ae_eq
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:21:43.923831+00:00
-- url     : https://prove2.me/submissions/feb8830a-ac5c-4905-ab6d-d7e166029bf7

import Definitions.hex_c0.hex_aa.Def_SourceProof_ab7eaa8ef4ca09c9e29c494e

import Definitions.hex_2e.hex_58.Def_LevyStochCalc_Brownian_ItoIntegrandComplete_F000
import Definitions.hex_d9.hex_83.Def_LevyStochCalc_Brownian_ItoL2CompletionConvergence_F002
import Definitions.hex_94.hex_2e.Def_LevyStochCalc_Probability_PredictableModification_F001

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Predictable representatives of progressive integrands

The elementary integrands of the `L²` theory — finite sums of a coefficient measurable at the
left endpoint of a cell, carried on that cell — are predictable, and the predictable processes
are closed under pointwise upper limits. Since the elementary integrands are dense in the
progressive integrands of finite energy, a progressive integrand agrees with a predictable one
almost everywhere in time and sample point.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace LevyStochCalc.Probability

universe u

variable {Ω : Type u} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ mΩ}

section Cells

end Cells

section Modification

open Brownian.Ito

variable {P : Measure Ω} [IsProbabilityMeasure P]

theorem _root_.solution (ℱ : Filtration ℝ ‹MeasurableSpace Ω›) {H : Ω → ℝ → ℝ}
    (hm : Measurable (Function.uncurry H)) (hp : ProgressivelyMeasurable ℱ H)
    {T : ℝ} (hT : 0 < T) (hfin : energy P T H ≠ ⊤) :
    ∃ K : Ω → ℝ → ℝ, Predictable ℱ K ∧
      (fun p : Ω × ℝ => H p.1 p.2) =ᵐ[energyMeasure P T] fun p : Ω × ℝ => K p.1 p.2 := by
  first
  | exact Prove2MeSourceProof.h_ab7eaa8ef4ca09c9e29c494e
  | apply Prove2MeSourceProof.h_ab7eaa8ef4ca09c9e29c494e <;> assumption

