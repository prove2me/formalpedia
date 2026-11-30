-- Prove2me | Theorems.hex_45.hex_6a.Thm_ProbabilityTheory_ClassD_uniformIntegrable_of_countable_range
-- name    : ProbabilityTheory.ClassD.uniformIntegrable_of_countable_range
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:15:13.983691+00:00
-- url     : https://prove2.me/theorems/456a3bd3-1fab-4dfe-a7dc-003ffae1f7bb
-- title:
--   Probability Theory Class D: uniform Integrable of countable range
-- statement:
--   For a process of class D, the stopped values at finite stopping times with countable range are
--   uniformly integrable.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/DoobMeyer.lean#L1129-L1137

import Definitions.hex_fc.hex_e2.Def_BrownianMotion_StochasticIntegral_ClassD_F000
import Definitions.hex_86.hex_b9.Def_BrownianMotion_StochasticIntegral_ClassD_F003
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

theorem ProbabilityTheory.ClassD.uniformIntegrable_of_countable_range {ι Ω : Type*} [LinearOrder ι]
    [OrderTop ι] [MeasurableSpace ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {S : ι → Ω → ℝ}
    {𝓕 : Filtration ι mΩ} (hd : ClassD S 𝓕 P) :
    UniformIntegrable (fun (τ : {T : Ω → WithTop ι | IsStoppingTime 𝓕 T ∧ (∀ ω, T ω ≠ ⊤) ∧
      (Set.range T).Countable}) ↦ stoppedValue S τ.1) 1 P := by sorry
