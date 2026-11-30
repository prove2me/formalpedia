-- Prove2me | solution 1 for MeasurableSpace.DynkinSystem.has_iUnion_of_mono
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:17:24.976427+00:00
-- url     : https://prove2.me/submissions/5ac4eadc-38eb-4a67-a02f-87e94091238e

import Definitions.hex_57.hex_cd.Def_BrownianMotion_Auxiliary_SetAlgebra_F002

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



-- TODO: put this in Mathlib.MeasureTheory.PiSystem perhaps, just after
-- `MeasurableSpace.DynkinSystem.has_diff`

variable {α : Type*} (d : DynkinSystem α)

theorem solution {α : Type*} (d : DynkinSystem α)
    {A : ℕ → Set α} (h_mono : Monotone A) (hA : ∀ (i : ℕ), d.Has (A i)) : d.Has (⋃ i, A i) := by
  have h_union : d.Has (⋃ n, (A (n + 1) \ A n)) := by
    refine d.has_iUnion (fun i j hij  ↦ ?_) (fun n ↦ d.has_sdiff (hA _) (hA _) (h_mono n.le_succ))
    cases lt_or_gt_of_ne hij <;> simp only [disjoint_left, mem_sdiff, not_and, not_not, and_imp]
    · exact fun x hx₁ _ _ ↦ h_mono (by grind) hx₁
    · exact fun x hx₁ hx₂ hx₃ ↦ (hx₂ (h_mono (by grind) hx₃)).elim
  have : ⋃ n, A n = A 0 ∪ ⋃ n, A (n + 1) \ A n := by
    ext x
    simp only [mem_iUnion, mem_union]
    refine ⟨fun ⟨w, h⟩ ↦ ?_, by grind⟩
    contrapose! h
    exact w.recOn h.1 (by grind)
  refine this ▸ d.has_union (hA 0) h_union ?_
  simp only [disjoint_left, mem_iUnion, mem_sdiff, not_exists, not_and, not_not]
  exact fun x hx n _ ↦ h_mono n.zero_le hx
