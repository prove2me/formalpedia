-- Prove2me | solution 1 for YM195.thm3_universal_cubic_cancellation_law
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T15:35:29.461732+00:00
-- url     : https://prove2.me/submissions/7aece162-ebf4-41cf-8982-f9492a5de993

import Theorems.hex_97.hex_d9.Thm_YM195_add_assoc_z
import Theorems.hex_0c.hex_2d.Thm_YM195_add_mul_z
import Theorems.hex_ce.hex_e1.Thm_YM195_mul_add_z
import Theorems.hex_8c.hex_16.Thm_YM195_mul_assoc_z

open YM195

theorem solution (p q : Nat) :
    ((30 * q + 22 * p) + 8 * p = 30 * (q + p)) ∧
    (6 * (30 * q + 22 * p) = 12 * (15 * q + 11 * p)) ∧
    (15 * (8 * p) = 4 * (30 * p)) := by
  refine ⟨?_, ?_, ?_⟩
  · calc
      (30 * q + 22 * p) + 8 * p = 30 * q + (22 * p + 8 * p) := add_assoc_z (30 * q) (22 * p) (8 * p)
      _ = 30 * q + (22 + 8) * p := congrArg (30 * q + ·) (add_mul_z 22 8 p).symm
      _ = 30 * q + 30 * p := rfl
      _ = 30 * (q + p) := (mul_add_z 30 q p).symm
  · calc
      6 * (30 * q + 22 * p) = 6 * (30 * q) + 6 * (22 * p) := mul_add_z 6 (30 * q) (22 * p)
      _ = (6 * 30) * q + 6 * (22 * p) := congrArg (· + 6 * (22 * p)) (mul_assoc_z 6 30 q).symm
      _ = (6 * 30) * q + (6 * 22) * p := congrArg ((6 * 30) * q + ·) (mul_assoc_z 6 22 p).symm
      _ = (12 * 15) * q + (12 * 11) * p := rfl
      _ = 12 * (15 * q) + (12 * 11) * p := congrArg (· + (12 * 11) * p) (mul_assoc_z 12 15 q)
      _ = 12 * (15 * q) + 12 * (11 * p) := congrArg (12 * (15 * q) + ·) (mul_assoc_z 12 11 p)
      _ = 12 * (15 * q + 11 * p) := (mul_add_z 12 (15 * q) (11 * p)).symm
  · calc
      15 * (8 * p) = (15 * 8) * p := (mul_assoc_z 15 8 p).symm
      _ = (4 * 30) * p := rfl
      _ = 4 * (30 * p) := mul_assoc_z 4 30 p
