-- Prove2me | Theorems.hex_28.hex_e3.Thm_MeasureTheory_hittingBtwn_self
-- name    : MeasureTheory.hittingBtwn_self
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:59:04.480137+00:00
-- url     : https://prove2.me/theorems/28e31f3c-dcdb-4bb3-80ce-0c266f337d78
-- title:
--   Measure Theory: hitting Btwn self
-- statement:
--   The source theorem `MeasureTheory.hittingBtwn_self` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Upcrossing.lean#L17-L24

import Mathlib.Probability.Martingale.Upcrossing

/-
Copyright (c) 2026 Rohit Manokaran. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rohit Manokaran
-/


open MeasureTheory

variable {ι Ω β : Type*} {mΩ : MeasurableSpace Ω}
  {f g : ℕ → Ω → ℝ} {a b : ℝ} {N : ℕ} {ω : Ω}

@[simp]
theorem MeasureTheory.hittingBtwn_self [ConditionallyCompletePartialOrderInf ι]
    (f : ι → Ω → β) (s : Set β) (n : ι) (ω : Ω) :
    hittingBtwn f s n n ω = n := by sorry
