-- Prove2me | Theorems.hex_45.hex_05.Thm_MeasureTheory_VectorMeasure_measurable_coe
-- name    : MeasureTheory.VectorMeasure.measurable_coe
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:56:06.158706+00:00
-- url     : https://prove2.me/theorems/4505b14b-db94-44ad-b19d-c66f8ddbdf82
-- title:
--   Measure Theory Vector Measure: measurable coe
-- statement:
--   The source theorem `MeasureTheory.VectorMeasure.measurable_coe` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/MonotoneProcess.lean#L217-L221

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

open MeasureTheory.VectorMeasure

variable {ι : Type*} [MeasurableSpace ι]
variable [AddCommMonoid E] [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]

theorem MeasureTheory.VectorMeasure.measurable_coe {s : Set ι} (hs : MeasurableSet s) :
    Measurable fun μ : VectorMeasure ι E => μ s := by sorry
