-- Prove2me | solution 1 for MeasureTheory.le_upcrossingsBefore_of_alternating_BM8fd8dc52
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:15:43.226095+00:00
-- url     : https://prove2.me/submissions/4fc7d4d4-bc57-42ca-bfa9-7cfd6f909913

import Definitions.hex_78.hex_c1.Def_SourceProof_fe999cb8170900d5fe5aa7da_BM8fd8dc52
import Mathlib.Probability.Martingale.Upcrossing

/-
Copyright (c) 2026 Rohit Manokaran. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rohit Manokaran
-/


open MeasureTheory

variable {ι Ω β : Type*} {mΩ : MeasurableSpace Ω}
  {f g : ℕ → Ω → ℝ} {a b : ℝ} {N : ℕ} {ω : Ω}


theorem solution (hab : a < b) {m : ℕ} {c : ℕ → ℕ}
    (hmono : ∀ i, i + 1 < 2 * m → c i < c (i + 1)) (hN : ∀ i < 2 * m, c i < N)
    (ha : ∀ i < m, f (c (2 * i)) ω ≤ a) (hb : ∀ i < m, b ≤ f (c (2 * i + 1)) ω) :
    m ≤ upcrossingsBefore a b f N ω := by
  first
  | exact Prove2MeSourceProof.h_fe999cb8170900d5fe5aa7da
  | apply Prove2MeSourceProof.h_fe999cb8170900d5fe5aa7da <;> assumption
