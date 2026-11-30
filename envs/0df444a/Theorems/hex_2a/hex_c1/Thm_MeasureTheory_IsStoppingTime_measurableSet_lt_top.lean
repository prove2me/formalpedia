-- Prove2me | Theorems.hex_2a.hex_c1.Thm_MeasureTheory_IsStoppingTime_measurableSet_lt_top
-- name    : MeasureTheory.IsStoppingTime.measurableSet_lt_top
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:43:30.828578+00:00
-- url     : https://prove2.me/theorems/2ac123c6-6cb9-4323-b753-9854bfaf0d19
-- title:
--   Measure Theory Is Stopping Time: measurable Set lt top
-- statement:
--   The source theorem `MeasureTheory.IsStoppingTime.measurableSet_lt_top` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/PredictableTime.lean#L116-L131

import Definitions.hex_81.hex_5e.Def_BrownianMotion_StochasticIntegral_StochasticInterval_F000
import Definitions.hex_5b.hex_7a.Def_BrownianMotion_StochasticIntegral_StochasticInterval_F001
import Definitions.hex_b3.hex_73.Def_BrownianMotion_StochasticIntegral_StochasticInterval_F002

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

variable {mΩ} {P : Measure Ω}

theorem MeasureTheory.IsStoppingTime.measurableSet_lt_top (hτ : IsStoppingTime 𝓕 τ) [TopologicalSpace ι]
    [OrderTopology ι] [TopologicalSpace.SeparableSpace ι] :
    MeasurableSet[hτ.measurableSpace] {ω | τ ω < ⊤} := by sorry
