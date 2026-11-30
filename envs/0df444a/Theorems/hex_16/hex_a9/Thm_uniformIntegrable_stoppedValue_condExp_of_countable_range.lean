-- Prove2me | Theorems.hex_16.hex_a9.Thm_uniformIntegrable_stoppedValue_condExp_of_countable_range
-- name    : uniformIntegrable_stoppedValue_condExp_of_countable_range
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T05:08:00.63132+00:00
-- url     : https://prove2.me/theorems/16a9d53d-44e9-4953-9989-b7d59fd31b2a
-- title:
--   uniform Integrable stopped Value cond Exp of countable range
-- statement:
--   The source theorem `uniformIntegrable_stoppedValue_condExp_of_countable_range` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/DoobMeyer.lean#L1105-L1116

import Definitions.hex_fc.hex_e2.Def_BrownianMotion_StochasticIntegral_ClassD_F000
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Order.CompleteLattice.Group
import Mathlib.Probability.Martingale.Upcrossing
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Notation
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Bases
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.UniformSpace.Cauchy

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Doob-Meyer decomposition theorem

-/


open MeasureTheory Filter Order ProbabilityTheory Convexity
open scoped NNReal ENNReal Topology

section DenseMesh

end DenseMesh

section Estimate

section equation5

end equation5

end Estimate

theorem uniformIntegrable_stoppedValue_condExp_of_countable_range {ι Ω : Type*} [LinearOrder ι]
    [OrderTop ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {𝓕 : Filtration ι mΩ} {ξ : Ω → ℝ} :
    UniformIntegrable (fun (τ : {T : Ω → WithTop ι | IsStoppingTime 𝓕 T ∧ (∀ ω, T ω ≠ ⊤) ∧
      (Set.range T).Countable}) ↦ stoppedValue (fun i ↦ P[ξ | 𝓕 i]) τ.1) 1 P := by sorry
