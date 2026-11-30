-- Prove2me | solution 1 for IsRightContinuous.comp_of_monotone_of_continuous
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:25:41.182126+00:00
-- url     : https://prove2.me/submissions/ee699ea1-0d7f-4619-bdaf-1ba4e0650c47

import Theorems.hex_c0.hex_d3.Thm_IsCadlag_tendsto_nhdsLT_leftLim
import Theorems.hex_fa.hex_6c.Thm_IsCaglad_tendsto_nhdsGT_rightLim
import Definitions.hex_17.hex_66.Def_BrownianMotion_P2MCompat_Mathlib_Topology_Order_Cadlag_F001
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.Compact

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # cadlag functions

-/


open Filter TopologicalSpace Bornology
open scoped Topology ENNReal

variable {ι E : Type*} [TopologicalSpace ι]


theorem solution {κ : Type*} [LinearOrder ι]
    [PartialOrder κ] [TopologicalSpace κ] [TopologicalSpace E]
    {f : κ → E} (hf : IsRightContinuous f) {ψ : ι → κ} (hψ : Monotone ψ) (hψc : Continuous ψ) :
    IsRightContinuous (f ∘ ψ) := by
  intro x
  rw [continuousWithinAt_Ioi_iff_Ici]
  refine ContinuousWithinAt.comp (t := Set.Ici (ψ x)) ?_ hψc.continuousWithinAt fun y hy ↦ hψ hy
  exact continuousWithinAt_Ioi_iff_Ici.1 (hf (ψ x))
