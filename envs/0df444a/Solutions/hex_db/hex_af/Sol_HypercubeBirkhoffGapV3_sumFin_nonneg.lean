-- Prove2me | solution 1 for HypercubeBirkhoffGapV3.sumFin_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:28:19.358013+00:00
-- url     : https://prove2.me/submissions/8769d4cd-0a82-4073-b68c-c5a5aa04120a

import Mathlib
import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ

open HypercubeBirkhoffGapV3

theorem solution (f : Nat → Int) (m : Nat) (h : ∀ i, i < m → 0 ≤ f i) :
    0 ≤ sumFin f m := by
  induction m with
  | zero => simp [sumFin]
  | succ m ih =>
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h m (by omega)
    simp only [sumFin]; omega
