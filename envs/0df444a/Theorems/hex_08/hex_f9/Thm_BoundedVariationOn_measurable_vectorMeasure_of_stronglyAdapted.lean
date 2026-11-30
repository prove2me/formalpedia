-- Prove2me | Theorems.hex_08.hex_f9.Thm_BoundedVariationOn_measurable_vectorMeasure_of_stronglyAdapted
-- name    : BoundedVariationOn.measurable_vectorMeasure_of_stronglyAdapted
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:10:03.197413+00:00
-- url     : https://prove2.me/theorems/08f94ad9-4521-4273-8a57-f25c8f9d45d0
-- title:
--   Bounded Variation On: measurable vector Measure of strongly Adapted
-- statement:
--   The source theorem `BoundedVariationOn.measurable_vectorMeasure_of_stronglyAdapted` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/MonotoneProcess.lean#L325-L328

import Definitions.hex_b6.hex_98.Def_BrownianMotion_StochasticIntegral_MonotoneProcess_F003

/-
Copyright (c) 2026 Yongxi Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yongxi Lin
-/

/-! # The Keneral Associated with a Process

-/


open MeasureTheory Filter Function Set Topology ProbabilityTheory
open scoped ENNReal

variable {ι Ω E : Type*} [TopologicalSpace ι] [LinearOrder ι] {a b : ι}
variable {mΩ : MeasurableSpace Ω} {ℱ : Filtration ι mΩ}
variable {X : ι → Ω → ℝ} {Y : ι → Ω → E}

section StieltjesKernel

variable [OrderTopology ι] [DenselyOrdered ι]

variable [MeasurableSpace ι] [BorelSpace ι] [CompactIccSpace ι] [SecondCountableTopology ι]

end StieltjesKernel

namespace MeasureTheory.VectorMeasure

variable {ι : Type*} [MeasurableSpace ι]
variable [AddCommMonoid E] [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]

end MeasureTheory.VectorMeasure

section StronglyMeasurableLim

variable [OrderTopology ι] [SecondCountableTopology ι]
variable [NormedAddCommGroup E] [CompleteSpace E]

variable [DenselyOrdered ι]

variable [MeasurableSpace ι] [BorelSpace ι] [CompactIccSpace ι]

end StronglyMeasurableLim

open BoundedVariationOn

variable [OrderTopology ι] [DenselyOrdered ι] [MeasurableSpace ι] [BorelSpace ι]
   [CompactIccSpace ι] [SecondCountableTopology ι]
variable [NormedAddCommGroup E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

theorem BoundedVariationOn.measurable_vectorMeasure_of_stronglyAdapted
    (ha : StronglyAdapted ℱ Y) (hvar : ∀ ω, BoundedVariationOn (Y · ω) univ) :
    Measurable fun ω => (hvar ω).vectorMeasure := by sorry
