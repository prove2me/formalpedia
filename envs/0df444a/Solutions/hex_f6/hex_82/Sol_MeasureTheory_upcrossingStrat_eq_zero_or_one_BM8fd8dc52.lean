-- Prove2me | solution 1 for MeasureTheory.upcrossingStrat_eq_zero_or_one_BM8fd8dc52
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:20:54.801848+00:00
-- url     : https://prove2.me/submissions/4b18a80f-85de-43b0-8482-a7914b75971a

import Definitions.hex_61.hex_37.Def_SourceProof_c03a31f539676260fe3238a1
import Mathlib.Probability.Martingale.Upcrossing

/-
Copyright (c) 2026 Rohit Manokaran. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rohit Manokaran
-/


open MeasureTheory

variable {ι Ω β : Type*} {mΩ : MeasurableSpace Ω}
  {f g : ℕ → Ω → ℝ} {a b : ℝ} {N : ℕ} {ω : Ω}


theorem solution (a b : ℝ) (f : ℕ → Ω → ℝ) (N n : ℕ) (ω : Ω) :
    upcrossingStrat a b f N n ω = 0 ∨ upcrossingStrat a b f N n ω = 1 := by
  first
  | exact Prove2MeSourceProof.h_c03a31f539676260fe3238a1
  | apply Prove2MeSourceProof.h_c03a31f539676260fe3238a1 <;> assumption
