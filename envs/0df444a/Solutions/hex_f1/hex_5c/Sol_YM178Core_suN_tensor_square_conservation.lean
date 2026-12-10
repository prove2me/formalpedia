-- Prove2me | solution 1 for YM178Core.suN_tensor_square_conservation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:35:28.541589+00:00
-- url     : https://prove2.me/submissions/1b5c20a3-5a5a-4dd7-994c-4d2e5d3cb8d0

import Theorems.hex_44.hex_ad.Thm_YM178Core_mul_assoc_z

open YM178Core

theorem solution (k : Nat) :
    (k + 1) * (k + 2) + (k + 1) * k = 2 * ((k + 1) * (k + 1)) := by
  have hsum : (k + 2) + k = 2 * (k + 1) := by
    have e1 : (k + 2) + k = (k + 1) + (1 + k) := Nat.add_assoc (k + 1) 1 k
    have e2 : (k + 1) + (1 + k) = (k + 1) + (k + 1) := congrArg ((k + 1) + ·) (Nat.add_comm 1 k)
    exact e1.trans (e2.trans (Nat.two_mul (k + 1)).symm)
  rw [← Nat.mul_add (k + 1) (k + 2) k, hsum, ← mul_assoc_z (k + 1) 2 (k + 1),
      Nat.mul_comm (k + 1) 2, mul_assoc_z 2 (k + 1) (k + 1)]
