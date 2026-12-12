-- Prove2me | solution 1 for HardyCarlemanHilbertOpial.sumPairs_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T10:57:08.298981+00:00
-- url     : https://prove2.me/submissions/fb44faf4-187b-44a7-b522-659e73b30335

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial
theorem solution {g : Nat → Nat → Int}
    (hg : ∀ i j, 1 ≤ i → i < j → 0 ≤ g i j) : ∀ n : Nat, 0 ≤ sumPairs g n := by
  have h1 : ∀ n m : Nat, (∀ i, 1 ≤ i → i ≤ m → 0 ≤ g i (n+1)) → 0 ≤ sum1 (fun i => g i (n + 1)) m := by
    intro n m h
    induction m with
    | zero => simp [sum1]
    | succ k ih =>
      simp only [sum1]
      have := ih (fun i hi hik => h i hi (by omega))
      have := h (k+1) (by omega) (Nat.le_refl _)
      omega
  intro n
  induction n with
  | zero => simp [sumPairs]
  | succ k ih =>
    simp only [sumPairs]
    have := h1 k k (fun i hi hik => hg i (k+1) hi (by omega))
    omega
