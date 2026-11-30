-- Prove2me | Theorems.hex_2f.hex_09.Thm_MeasureTheory_hittingBtwn_congr
-- name    : MeasureTheory.hittingBtwn_congr
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:59:05.483896+00:00
-- url     : https://prove2.me/theorems/2f093e66-4ce0-4303-b7e1-15381e400718
-- title:
--   Measure Theory: hitting Btwn congr
-- statement:
--   The source theorem `MeasureTheory.hittingBtwn_congr` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Upcrossing.lean#L26-L32

import Mathlib.Probability.Martingale.Upcrossing

/-
Copyright (c) 2026 Rohit Manokaran. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rohit Manokaran
-/


open MeasureTheory

variable {ι Ω β : Type*} {mΩ : MeasurableSpace Ω}
  {f g : ℕ → Ω → ℝ} {a b : ℝ} {N : ℕ} {ω : Ω}

theorem MeasureTheory.hittingBtwn_congr {s : Set ℝ}
    (h : ∀ i ω, f i ω ∈ s ↔ g i ω ∈ s) (n m : ℕ) :
    hittingBtwn f s n m = hittingBtwn g s n m := by sorry
