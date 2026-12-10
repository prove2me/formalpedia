-- Prove2me | solution 1 for GlobalTheory.Poinc.exists_common
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T12:39:03.368675+00:00
-- url     : https://prove2.me/submissions/840dd302-f513-44bd-935e-e4bf6a8b15f1

import Mathlib

open Classical in
theorem solution {ι : Type} [Finite ι] (P : ι → ℕ → Prop) (hmul : ∀ i d d', P i d → d ∣ d' → 0 < d' → P i d')
    (h : ∀ i, ∃ d, 1 ≤ d ∧ P i d) : ∃ d, 1 ≤ d ∧ ∀ i, P i d := by
  haveI := Fintype.ofFinite ι
  choose f hf1 hf2 using h
  have hpos : 0 < ∏ i, f i := Finset.prod_pos (fun i _ => hf1 i)
  exact ⟨∏ i, f i, hpos, fun i => hmul i (f i) _ (hf2 i) (Finset.dvd_prod_of_mem f (Finset.mem_univ i)) hpos⟩
