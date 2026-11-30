-- Prove2me | solution 1 for MeasureTheory.isStoppingTime_piecewise_top
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:24:42.612681+00:00
-- url     : https://prove2.me/submissions/9e5ee58f-b8f3-40d1-be2a-198b863aaa11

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

variable [Preorder ι] {𝓕 : Filtration ι mΩ}
theorem solution [DecidablePred (· ∈ A)]
    (hτ : IsStoppingTime 𝓕 τ) (hA : MeasurableSet[hτ.measurableSpace] A) :
    IsStoppingTime 𝓕 (A.piecewise τ (fun _ ↦ ⊤)) := by
  intro t
  convert ((hτ.measurableSet A).1 hA).2 t
  apply Set.ext
  intro ω
  change ((if ω ∈ A then τ ω else ⊤) ≤ (t : WithTop ι)) ↔
    ω ∈ A ∧ τ ω ≤ (t : WithTop ι)
  split_ifs <;> simp_all
