-- Prove2me | solution 1 for YM197.mul_le_mul_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:56:18.44498+00:00
-- url     : https://prove2.me/submissions/3f9654c9-bb6e-482a-bdbd-e8d1131af8c8

import Theorems.hex_0f.hex_a4.Thm_YM197_le_trans_z
import Theorems.hex_ab.hex_80.Thm_YM197_mul_comm_z
import Theorems.hex_dd.hex_8f.Thm_YM197_mul_le_mul_right_z

open YM197

theorem solution {a b c d : Nat} (h1 : a <= b) (h2 : c <= d) : a * c <= b * d :=
  le_trans_z
    (mul_le_mul_right_z h1 c)
    (Eq.ndrec (motive := fun x => x <= b * d)
      (Eq.ndrec (motive := fun y => c * b <= y) (mul_le_mul_right_z h2 b) (mul_comm_z d b))
      (mul_comm_z c b))
