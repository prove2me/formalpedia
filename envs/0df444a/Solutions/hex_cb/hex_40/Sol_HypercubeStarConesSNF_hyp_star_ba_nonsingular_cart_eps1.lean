-- Prove2me | solution 1 for HypercubeStarConesSNF.hyp_star_ba_nonsingular_cart_eps1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:20:56.420558+00:00
-- url     : https://prove2.me/submissions/0f006e69-a0ac-4ac2-af1e-62d0a47b6942

import Theorems.hex_e0.hex_9a.Thm_HypercubeStarConesSNF_pow2_gt_succ

open HypercubeStarConesSNF

theorem solution (a d m : Nat) (ha : 2 ≤ a) (hd : 2 ≤ d) (_hm : 2 ≤ m) :
    (a - 1) * (d * d) < 2 ^ d * a * (d * m + d - 2 * m) + (a - 1) * m := by
  have hp : d < 2 ^ d := by have h := pow2_gt_succ d hd; omega
  have h0 : 2 * m ≤ d * m := Nat.mul_le_mul_right m hd
  have hdm : d ≤ d * m + d - 2 * m := by omega
  have hpowd : d * d < 2 ^ d * d := Nat.mul_lt_mul_of_pos_right hp (by omega)
  have h1 : (a - 1) * (d * d) < a * (d * d) :=
    Nat.mul_lt_mul_of_pos_right (by omega : a - 1 < a) (Nat.mul_pos (by omega) (by omega))
  have h2 : a * (d * d) < a * (2 ^ d * d) := Nat.mul_lt_mul_of_pos_left hpowd (by omega)
  have h3 : a * (2 ^ d * d) ≤ a * (2 ^ d * (d * m + d - 2 * m)) :=
    Nat.mul_le_mul_left a (Nat.mul_le_mul_left (2 ^ d) hdm)
  have h4 : a * (2 ^ d * (d * m + d - 2 * m)) = 2 ^ d * a * (d * m + d - 2 * m) := by
    rw [← Nat.mul_assoc, Nat.mul_comm a (2 ^ d)]
  omega
