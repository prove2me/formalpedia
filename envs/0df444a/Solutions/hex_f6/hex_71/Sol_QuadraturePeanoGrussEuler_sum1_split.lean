-- Prove2me | solution 1 for QuadraturePeanoGrussEuler.sum1_split
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:24:42.604976+00:00
-- url     : https://prove2.me/submissions/2b81df22-6065-4de3-a5e5-6e18716b9406

import Definitions.hex_68.hex_b1.Def_QuadraturePeanoGrussEuler_9Z99G8

open QuadraturePeanoGrussEuler

theorem solution (g : Nat → Int) (a : Nat) :
    ∀ b : Nat, sum1 g (a + b) = sum1 g a + sum1 (fun j => g (a + j)) b
  | 0 => by simp [sum1]
  | b + 1 => by
    have ih := solution g a b
    have hadd : a + (b + 1) = (a + b) + 1 := by omega
    rw [hadd, sum1, sum1, ih, ← hadd]
    omega
