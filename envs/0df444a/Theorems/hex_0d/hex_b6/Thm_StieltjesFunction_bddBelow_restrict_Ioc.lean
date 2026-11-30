-- Prove2me | Theorems.hex_0d.hex_b6.Thm_StieltjesFunction_bddBelow_restrict_Ioc
-- name    : StieltjesFunction.bddBelow_restrict_Ioc
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:17:48.560109+00:00
-- url     : https://prove2.me/theorems/0db63514-a36c-487a-a045-b3092b9d4a79
-- title:
--   Stieltjes Function: bdd Below restrict Ioc
-- statement:
--   The source theorem `StieltjesFunction.bddBelow_restrict_Ioc` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/MonotoneProcess.lean#L43-L45

import Definitions.hex_1f.hex_03.Def_BrownianMotion_StochasticIntegral_MonotoneProcess_F000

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

theorem StieltjesFunction.bddBelow_restrict_Ioc (f : StieltjesFunction ι) :
    BddBelow (range (f.restrict (Ioc a b))) := by sorry
