-- Prove2me | Theorems.hex_20.hex_a4.Thm_MeasureTheory_upcrossingsBefore_lt_of_exists_upcrossing_u0027__p2m_93b72155554b
-- name    : MeasureTheory.upcrossingsBefore_lt_of_exists_upcrossing_u0027__p2m_93b72155554b
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:09:00.365213+00:00
-- url     : https://prove2.me/theorems/20a410c0-56c8-4ded-bbe1-c6eb5fd9c7bf
-- title:
--   Measure Theory: upcrossings Before lt of exists upcrossing
-- statement:
--   The source theorem `MeasureTheory.upcrossingsBefore_lt_of_exists_upcrossing'` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Upcrossing.lean#L124-L142

import Mathlib.Probability.Martingale.Upcrossing

/-
Copyright (c) 2026 Rohit Manokaran. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rohit Manokaran
-/


open MeasureTheory

variable {ι Ω β : Type*} {mΩ : MeasurableSpace Ω}
  {f g : ℕ → Ω → ℝ} {a b : ℝ} {N : ℕ} {ω : Ω}

theorem MeasureTheory.upcrossingsBefore_lt_of_exists_upcrossing_u0027__p2m_93b72155554b (hab : a < b) {N₁ N₂ : ℕ} (hN₁ : N ≤ N₁)
    (hN₁' : f N₁ ω ≤ a) (hN₂ : N₁ ≤ N₂) (hN₂' : b ≤ f N₂ ω) :
    upcrossingsBefore a b f N ω < upcrossingsBefore a b f (N₂ + 1) ω := by sorry
