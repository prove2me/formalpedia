-- Prove2me | Theorems.hex_45.hex_d3.Thm_StieltjesFunction_measure_restrict_Ioc
-- name    : StieltjesFunction.measure_restrict_Ioc
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:17:53.690278+00:00
-- url     : https://prove2.me/theorems/45d31f7b-852c-4aef-b9b6-820b87d0a30d
-- title:
--   Stieltjes Function: measure restrict Ioc
-- statement:
--   The source theorem `StieltjesFunction.measure_restrict_Ioc` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/MonotoneProcess.lean#L103-L115

import Definitions.hex_1f.hex_03.Def_BrownianMotion_StochasticIntegral_MonotoneProcess_F000
import Definitions.hex_de.hex_66.Def_BrownianMotion_StochasticIntegral_MonotoneProcess_F001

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



variable [OrderTopology ι] [DenselyOrdered ι]

variable [MeasurableSpace ι] [BorelSpace ι] [CompactIccSpace ι] [SecondCountableTopology ι]

theorem StieltjesFunction.measure_restrict_Ioc (f : StieltjesFunction ι) (hab : a < b) :
    (f.restrict (Ioc a b)).measure univ = ENNReal.ofReal (f b - f a) := by sorry
