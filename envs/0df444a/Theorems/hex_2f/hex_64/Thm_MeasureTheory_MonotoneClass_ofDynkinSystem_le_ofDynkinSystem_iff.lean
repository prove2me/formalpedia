-- Prove2me | Theorems.hex_2f.hex_64.Thm_MeasureTheory_MonotoneClass_ofDynkinSystem_le_ofDynkinSystem_iff
-- name    : MeasureTheory.MonotoneClass.ofDynkinSystem_le_ofDynkinSystem_iff
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:47:14.524847+00:00
-- url     : https://prove2.me/theorems/2f644d0b-8bda-457b-878d-3132c8cd2af2
-- title:
--   Measure Theory Monotone Class: of Dynkin System le of Dynkin System iff
-- statement:
--   The source theorem `MeasureTheory.MonotoneClass.ofDynkinSystem_le_ofDynkinSystem_iff` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/SetAlgebra.lean#L140-L141

import Definitions.hex_4f.hex_88.Def_BrownianMotion_Auxiliary_SetAlgebra_F001
import Definitions.hex_3e.hex_85.Def_BrownianMotion_Auxiliary_SetAlgebra_F003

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

theorem MeasureTheory.MonotoneClass.ofDynkinSystem_le_ofDynkinSystem_iff {d₁ d₂ : DynkinSystem α} :
    ofDynkinSystem d₁ ≤ ofDynkinSystem d₂ ↔ d₁ ≤ d₂ := by sorry
