-- Prove2me | Theorems.hex_2b.hex_4d.Thm_MeasureTheory_MonotoneClass_ofMeasurableSpace_le_ofMeasurableSpace_iff
-- name    : MeasureTheory.MonotoneClass.ofMeasurableSpace_le_ofMeasurableSpace_iff
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:47:12.497412+00:00
-- url     : https://prove2.me/theorems/2b4d2fe7-4984-5162-b965-2e4fc031e9b6
-- title:
--   Measure Theory Monotone Class: of Measurable Space le of Measurable Space iff
-- statement:
--   The source theorem `MeasureTheory.MonotoneClass.ofMeasurableSpace_le_ofMeasurableSpace_iff` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/SetAlgebra.lean#L147-L148

import Definitions.hex_4f.hex_88.Def_BrownianMotion_Auxiliary_SetAlgebra_F001
import Definitions.hex_a2.hex_47.Def_BrownianMotion_Auxiliary_SetAlgebra_F004

/-
Copyright (c) 2024 Etienne Marion. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Etienne Marion
-/


open MeasurableSpace Set

open MeasureTheory

variable {α : Type*}

/-
This file is ready to be upstreamed to Mathlilb almost as it is, just move the PiSystem section to
the Mathlib.MeasureTheory.PiSystem file, the rest can be put at the end of
Mathlib.MeasureTheory.SetAlgebra as it is.
Remember to update the docstrings of the Mathlib files accordingly.
-/

open MeasureTheory.MonotoneClass

variable (C : MonotoneClass α)

section PiSystem

-- TODO: put this in Mathlib.MeasureTheory.PiSystem perhaps, just after
-- `MeasurableSpace.DynkinSystem.has_diff`

variable {α : Type*} (d : DynkinSystem α)

end PiSystem

theorem MeasureTheory.MonotoneClass.ofMeasurableSpace_le_ofMeasurableSpace_iff {m₁ m₂ : MeasurableSpace α} :
    ofMeasurableSpace m₁ ≤ ofMeasurableSpace m₂ ↔ m₁ ≤ m₂ := by sorry
