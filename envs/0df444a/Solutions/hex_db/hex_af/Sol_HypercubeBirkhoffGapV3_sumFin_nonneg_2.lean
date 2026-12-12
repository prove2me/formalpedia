-- Prove2me | solution 2 for HypercubeBirkhoffGapV3.sumFin_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:30:23.494931+00:00
-- url     : https://prove2.me/submissions/1f467baf-00e7-4b1d-b85b-39541e2c9f58

import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ

open HypercubeBirkhoffGapV3

theorem solution (f : Nat → Int) (m : Nat) (h : ∀ i, i < m → 0 ≤ f i) :
    0 ≤ sumFin f m := by
  induction m with
  | zero => simp [sumFin]
  | succ m ih =>
    simp only [sumFin]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h m (by omega)
    omega
