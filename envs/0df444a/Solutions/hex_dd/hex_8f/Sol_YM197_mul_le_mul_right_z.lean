-- Prove2me | solution 1 for YM197.mul_le_mul_right_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:56:01.995266+00:00
-- url     : https://prove2.me/submissions/b976c42e-424a-492f-9bbf-087d10c82a43

import Theorems.hex_1a.hex_21.Thm_YM197_add_le_add_left_z
import Theorems.hex_51.hex_ef.Thm_YM197_add_le_add_right_z
import Theorems.hex_0f.hex_a4.Thm_YM197_le_trans_z

open YM197

theorem solution {a b : Nat} (h : a <= b) : (c : Nat) -> a * c <= b * c
  | 0 => Nat.le.refl
  | Nat.succ c =>
      le_trans_z
        (add_le_add_right_z (solution h c) a)
        (add_le_add_left_z h (b * c))
