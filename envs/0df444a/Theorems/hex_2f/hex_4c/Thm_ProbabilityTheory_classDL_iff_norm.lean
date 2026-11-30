-- Prove2me | Theorems.hex_2f.hex_4c.Thm_ProbabilityTheory_classDL_iff_norm
-- name    : ProbabilityTheory.classDL_iff_norm
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:25:08.186914+00:00
-- url     : https://prove2.me/theorems/2f4cfd05-b328-5bb6-978f-73e5aef11193
-- title:
--   Probability Theory: class DL iff norm
-- statement:
--   The source theorem `ProbabilityTheory.classDL_iff_norm` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/ClassD.lean#L204-L219

import Definitions.hex_32.hex_52.Def_BrownianMotion_StochasticIntegral_ClassD_F004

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

theorem ProbabilityTheory.classDL_iff_norm [BorelSpace ι] (hX : IsStronglyProgressive 𝓕 X) :
    ClassDL X 𝓕 P ↔ ClassDL (fun t ω ↦ ‖X t ω‖) 𝓕 P := by sorry
