-- Prove2me | solution 1 for QuadraturePeanoGrussEuler.sum1_rev
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:25:16.032756+00:00
-- url     : https://prove2.me/submissions/08c03e7c-c12c-4f7c-a306-de0929b4ed85

import Definitions.hex_68.hex_b1.Def_QuadraturePeanoGrussEuler_9Z99G8

open QuadraturePeanoGrussEuler

theorem solution (g : Nat → Int) (n : Nat) :
    ∀ m : Nat, m ≤ n → sum1 (fun j => g (n - j)) m = sum1 (fun j => g (n - m + j - 1)) m
  | 0, _ => by simp [sum1]
  | m + 1, hm => by
    have ih := solution g n m (by omega)
    rw [sum1, ih]
    have hshift : ∀ r : Nat, r ≤ m →
        sum1 (fun j => g (n - (m + 1) + j - 1)) (r + 1)
          = g (n - (m + 1)) + sum1 (fun j => g (n - m + j - 1)) r := by
      intro r hr
      induction r with
      | zero =>
        simp only [sum1]
        have hidx : n - (m + 1) + 1 - 1 = n - (m + 1) := by omega
        rw [hidx]; omega
      | succ k ihk =>
        have hstep : sum1 (fun j => g (n - (m + 1) + j - 1)) (k + 2)
            = sum1 (fun j => g (n - (m + 1) + j - 1)) (k + 1) + g (n - (m + 1) + (k + 2) - 1) := rfl
        have hstepR : sum1 (fun j => g (n - m + j - 1)) (k + 1)
            = sum1 (fun j => g (n - m + j - 1)) k + g (n - m + (k + 1) - 1) := rfl
        rw [hstep, hstepR, ihk (by omega)]
        have hidx : n - (m + 1) + (k + 2) - 1 = n - m + (k + 1) - 1 := by omega
        rw [hidx]; omega
    rw [hshift m (Nat.le_refl m)]
    omega
