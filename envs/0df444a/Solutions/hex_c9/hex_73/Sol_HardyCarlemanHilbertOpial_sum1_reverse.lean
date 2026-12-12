-- Prove2me | solution 1 for HardyCarlemanHilbertOpial.sum1_reverse
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T11:09:46.02282+00:00
-- url     : https://prove2.me/submissions/324bb3ec-1c31-461b-98d0-bca7d3befd45

import Mathlib
import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial 
theorem solution (f g : Nat → Int) :
    ∀ M : Nat, (∀ k, 1 ≤ k → k ≤ M → g (M + 1 - k) = f k) → sum1 g M = sum1 f M := by
  have hs : ∀ (f : Nat → Int) M, sum1 f M = ∑ i ∈ Finset.range M, f (i+1) := by
    intro f M
    induction M with
    | zero => simp [sum1]
    | succ n ih => rw [sum1, ih, Finset.sum_range_succ]
  intro M h
  rw [hs, hs]
  rw [← Finset.sum_range_reflect (fun i => f (i+1)) M]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have := h (M - 1 - i + 1) (by omega) (by omega)
  have e : M + 1 - (M - 1 - i + 1) = i + 1 := by omega
  rw [e] at this
  exact this
