-- Prove2me | Theorems.hex_2c.hex_88.Thm_weights_sum_predictableSeqStep_ae_eq
-- name    : weights_sum_predictableSeqStep_ae_eq
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T05:15:59.648144+00:00
-- url     : https://prove2.me/theorems/2c88366e-0d95-4fcc-bbfb-ba5d63f5781d
-- title:
--   weights sum predictable Seq Step ae eq
-- statement:
--   The source theorem `weights_sum_predictableSeqStep_ae_eq` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/DoobMeyer.lean#L1349-L1377

import Definitions.hex_9c.hex_81.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F012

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


variable {ι Ω : Type*} [TopologicalSpace ι] [SecondCountableTopology ι] [LinearOrder ι]
  [OrderBot ι] [OrderTop ι] [OrderTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {S : ι → Ω → ℝ} {𝓕 : Filtration ι mΩ} {a : ℕ → StdSimplex ℝ ℕ} {M : Ω → ℝ}

variable [IsFiniteMeasure P]

theorem weights_sum_predictableSeqStep_ae_eq (hs : Submartingale S 𝓕 P)
    (ha0 : ∀ n, ∀ m < n, (a n).weights m = 0) {t : ι} {k n : ℕ}
    (hk : denseEnum ι k = t) (hkn : k < n) :
    ((a n).weights.sum fun m r ↦ r • predictableSeqStep P S 𝓕 m) t =ᵐ[P]
      S t - ((a n).weights.sum fun m r ↦ r • martingaleSeqStep P S 𝓕 m) t := by sorry
