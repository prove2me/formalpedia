-- Prove2me | Theorems.hex_41.hex_72.Thm_MeasureTheory_StronglyAdapted_indexComap
-- name    : MeasureTheory.StronglyAdapted.indexComap
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:49:10.720127+00:00
-- url     : https://prove2.me/theorems/417222a6-e863-561b-98c8-bedaad09f612
-- title:
--   Measure Theory Strongly Adapted: index Comap
-- statement:
--   The source theorem `MeasureTheory.StronglyAdapted.indexComap` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Filtration.lean#L35-L36

import Definitions.hex_8d.hex_6a.Def_BrownianMotion_Auxiliary_Filtration_F000_BM8fd8dc52

/-
Copyright (c) 2025 Thomas Zhu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Zhu
-/


open MeasureTheory



variable {ι ι' Ω : Type*} [Preorder ι] [Preorder ι'] {mΩ : MeasurableSpace Ω}

variable {𝓕 : Filtration ι mΩ} {f : ι' → ι} (hf : Monotone f)

variable {E : Type*} [TopologicalSpace E] {X : ι → Ω → E}

theorem MeasureTheory.StronglyAdapted.indexComap (hX : StronglyAdapted 𝓕 X) (hf : Monotone f) :
    StronglyAdapted (𝓕.indexComap hf) (X ∘ f) := by sorry
