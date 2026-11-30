-- Prove2me | solution 1 for MeasureTheory.upcrossingStrat_congr
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:20:08.541891+00:00
-- url     : https://prove2.me/submissions/5fbe11a0-3a33-4f14-b021-1bf3b615c0cb

import Definitions.hex_68.hex_f0.Def_SourceProof_6915d91b2c3dd3e3da8c9c35
import Mathlib.Probability.Martingale.Upcrossing

/-
Copyright (c) 2026 Rohit Manokaran. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rohit Manokaran
-/


open MeasureTheory

variable {ι Ω β : Type*} {mΩ : MeasurableSpace Ω}
  {f g : ℕ → Ω → ℝ} {a b : ℝ} {N : ℕ} {ω : Ω}

theorem solution
    (hIic : ∀ i ω, f i ω ≤ a ↔ g i ω ≤ a) (hIci : ∀ i ω, b ≤ f i ω ↔ b ≤ g i ω) (n : ℕ) :
    upcrossingStrat a b f N n = upcrossingStrat a b g N n := by
  first
  | exact Prove2MeSourceProof.h_6915d91b2c3dd3e3da8c9c35
  | apply Prove2MeSourceProof.h_6915d91b2c3dd3e3da8c9c35 <;> assumption
