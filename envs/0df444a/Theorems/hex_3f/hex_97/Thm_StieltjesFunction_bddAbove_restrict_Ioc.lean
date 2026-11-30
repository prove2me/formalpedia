-- Prove2me | Theorems.hex_3f.hex_97.Thm_StieltjesFunction_bddAbove_restrict_Ioc
-- name    : StieltjesFunction.bddAbove_restrict_Ioc
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:17:46.018762+00:00
-- url     : https://prove2.me/theorems/3f97c2f3-b876-46be-a994-69c94154e582
-- title:
--   Stieltjes Function: bdd Above restrict Ioc
-- statement:
--   The source theorem `StieltjesFunction.bddAbove_restrict_Ioc` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/MonotoneProcess.lean#L39-L41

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

theorem StieltjesFunction.bddAbove_restrict_Ioc (f : StieltjesFunction ι) :
    BddAbove (range (f.restrict (Ioc a b))) := by sorry
