-- Prove2me | solution 1 for Airr_911T00.hyp_path_n3_th1_gt2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:47:37.8176+00:00
-- url     : https://prove2.me/submissions/b19f9169-0b65-4a69-ad7e-0558ca4bb671

import Theorems.hex_e5.hex_db.Thm_Airr_911T00_mul_le_mul_both
import Theorems.hex_04.hex_a0.Thm_Airr_911T00_pow2_ge_4d

open Airr_911T00

theorem solution (d : Nat) (hd : 3 ≤ d) :
    2 * (d * d - 2) < 2 ^ d * (2 * d - 3) := by
  by_cases hd3 : d = 3
  · subst hd3; decide
  · have hd4 : 4 ≤ d := by omega
    have h1 : 4 * d ≤ 2 ^ d := pow2_ge_4d d hd4
    have h2 : d ≤ 2 * d - 3 := by omega
    have hmul : (2 * d) * d ≤ (4 * d) * (2 * d - 3) := mul_le_mul_both (by omega) h2
    have heq : 2 * (d * d) = (2 * d) * d := (Nat.mul_assoc 2 d d).symm
    have hpow : (4 * d) * (2 * d - 3) ≤ 2 ^ d * (2 * d - 3) := Nat.mul_le_mul_right (2 * d - 3) h1
    have hdd : 2 ≤ d * d := Nat.le_trans (by omega) (mul_le_mul_both (by omega : 2 ≤ d) (by omega : 2 ≤ d))
    omega
