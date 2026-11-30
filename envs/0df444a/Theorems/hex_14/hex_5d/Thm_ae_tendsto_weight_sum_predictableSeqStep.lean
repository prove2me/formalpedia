-- Prove2me | Theorems.hex_14.hex_5d.Thm_ae_tendsto_weight_sum_predictableSeqStep
-- name    : ae_tendsto_weight_sum_predictableSeqStep
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:26:46.251594+00:00
-- url     : https://prove2.me/theorems/145da074-c785-4df8-8869-6ce6e158650b
-- title:
--   ae tendsto weight sum predictable Seq Step
-- statement:
--   The source theorem `ae_tendsto_weight_sum_predictableSeqStep` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/DoobMeyer.lean#L1508-L1514

import Definitions.hex_31.hex_1b.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F013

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

section UniformIntegrability

end UniformIntegrability

-- We define the step extensions of the discrete martingale and predictable parts.
section StepProcesses

end StepProcesses

-- Convergence of convex combinations of the step processes, for generic weights.
section WeightsSumConv

variable {ι Ω : Type*} [TopologicalSpace ι] [SecondCountableTopology ι] [LinearOrder ι]
  [OrderBot ι] [OrderTop ι] [OrderTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {S : ι → Ω → ℝ} {𝓕 : Filtration ι mΩ} {a : ℕ → StdSimplex ℝ ℕ} {M : Ω → ℝ}

variable [IsFiniteMeasure P]

end WeightsSumConv

-- We define the martingale part in the Doob-Meyer decomposition: the càdlàg modification of the
-- martingale of conditional expectations of the `L¹` limit `martingaleLim`.




variable {ι Ω : Type*} [TopologicalSpace ι] [SecondCountableTopology ι]
  [MeasurableSpace ι] [LinearOrder ι] [OrderBot ι] [OrderTop ι] [OrderTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {S : ι → Ω → ℝ} {𝓕 : Filtration ι mΩ}

theorem ae_tendsto_weight_sum_predictableSeqStep (hd : ClassD S 𝓕 P) (hs : Submartingale S 𝓕 P) :
    ∀ᵐ ω ∂P, ∀ t ∈ denseSet ι, Tendsto (fun n ↦ ((weight hd hs n).weights.sum
      fun m r ↦ r • predictableSeqStep P S 𝓕 m) t ω) atTop
      (𝓝 (S t ω - P[martingaleLim hd hs | 𝓕 t] ω)) := by sorry
