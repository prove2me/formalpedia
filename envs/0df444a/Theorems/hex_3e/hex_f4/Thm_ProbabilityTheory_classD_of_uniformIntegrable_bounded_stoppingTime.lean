-- Prove2me | Theorems.hex_3e.hex_f4.Thm_ProbabilityTheory_classD_of_uniformIntegrable_bounded_stoppingTime
-- name    : ProbabilityTheory.classD_of_uniformIntegrable_bounded_stoppingTime
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:25:20.793898+00:00
-- url     : https://prove2.me/theorems/3ef48a03-9c76-4837-9d4a-179a35773f66
-- title:
--   Probability Theory: class D of uniform Integrable bounded stopping Time
-- statement:
--   The source theorem `ProbabilityTheory.classD_of_uniformIntegrable_bounded_stoppingTime` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/ClassD.lean#L221-L244

import Definitions.hex_86.hex_b9.Def_BrownianMotion_StochasticIntegral_ClassD_F003

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Locally integrable, class D, class DL

-/


open MeasureTheory Filter Function TopologicalSpace
open scoped ENNReal Topology

namespace MeasureTheory

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [MeasurableSpace ι] [BorelSpace ι] [NormedAddCommGroup E] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X : ι → Ω → E} {τ : Ω → WithTop ι} {𝓕 : Filtration ι mΩ}

end MeasureTheory

open ProbabilityTheory

variable {ι Ω E : Type*} [NormedAddCommGroup E] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X : ι → Ω → E}

section Defs

variable [Preorder ι] [Nonempty ι] [MeasurableSpace ι]

end Defs



variable [LinearOrder ι] {𝓕 : Filtration ι mΩ}



variable [OrderBot ι] [MeasurableSpace ι]

variable [TopologicalSpace ι] [SecondCountableTopology ι] [OrderTopology ι]

theorem ProbabilityTheory.classD_of_uniformIntegrable_bounded_stoppingTime
    (hX : UniformIntegrable (fun T : {T | IsStoppingTime 𝓕 T ∧ ∃ t : ι, ∀ ω, T ω ≤ t}
      ↦ stoppedValue X T) 1 P) (hm : IsStronglyProgressive 𝓕 X) :
    ClassD X 𝓕 P := by sorry
