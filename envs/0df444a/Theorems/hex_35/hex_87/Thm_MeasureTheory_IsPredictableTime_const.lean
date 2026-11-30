-- Prove2me | Theorems.hex_35.hex_87.Thm_MeasureTheory_IsPredictableTime_const
-- name    : MeasureTheory.IsPredictableTime.const
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:43:31.479049+00:00
-- url     : https://prove2.me/theorems/35879818-e8a5-4293-9ab7-959b8fad4971
-- title:
--   Measure Theory Is Predictable Time: const
-- statement:
--   The source theorem `MeasureTheory.IsPredictableTime.const` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/PredictableTime.lean#L83-L112

import Definitions.hex_0f.hex_5a.Def_BrownianMotion_StochasticIntegral_PredictableTime_F000

/-
Copyright (c) 2026 Etienne Marion. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Etienne Marion
-/


open ProbabilityTheory ENNReal Filter
open scoped Topology

open MeasureTheory

variable {ι Ω : Type*} [mΩ : MeasurableSpace Ω]
  {τ σ : Ω → WithTop ι} {A : Set Ω}

section Preorder

variable [Preorder ι] {𝓕 : Filtration ι mΩ}

variable [OrderBot ι]

end Preorder

variable [LinearOrder ι] [OrderBot ι] {𝓕 : Filtration ι mΩ}

theorem MeasureTheory.IsPredictableTime.const [TopologicalSpace ι] [OrderTopology ι] [FirstCountableTopology ι]
    (𝓕 : Filtration ι mΩ) (t : WithTop ι) :
    IsPredictableTime 𝓕 (fun _ ↦ t) := by sorry
