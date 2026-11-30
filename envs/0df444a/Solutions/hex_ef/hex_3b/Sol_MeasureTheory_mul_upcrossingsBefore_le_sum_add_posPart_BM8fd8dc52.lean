-- Prove2me | solution 1 for MeasureTheory.mul_upcrossingsBefore_le_sum_add_posPart_BM8fd8dc52
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:15:48.585213+00:00
-- url     : https://prove2.me/submissions/1b824f1b-130d-4994-8811-882247c0afb5

import Definitions.hex_9b.hex_e7.Def_SourceProof_ceeeabf2e648d9a4d6fbcd82_BM8fd8dc52
import Mathlib.Probability.Martingale.Upcrossing

/-
Copyright (c) 2026 Rohit Manokaran. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rohit Manokaran
-/


open MeasureTheory

variable {ι Ω β : Type*} {mΩ : MeasurableSpace Ω}
  {f g : ℕ → Ω → ℝ} {a b : ℝ} {N : ℕ} {ω : Ω}


theorem solution (hab : a < b) :
    (b - a) * upcrossingsBefore a b f N ω ≤
      (∑ k ∈ Finset.range N, upcrossingStrat a b f N k ω * (f (k + 1) - f k) ω) + (a - f N ω)⁺ := by
  first
  | exact Prove2MeSourceProof.h_ceeeabf2e648d9a4d6fbcd82
  | apply Prove2MeSourceProof.h_ceeeabf2e648d9a4d6fbcd82 <;> assumption
