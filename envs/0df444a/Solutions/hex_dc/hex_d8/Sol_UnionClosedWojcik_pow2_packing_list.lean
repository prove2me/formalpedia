-- Prove2me | solution 1 for UnionClosedWojcik.pow2_packing_list
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T18:10:44.908484+00:00
-- url     : https://prove2.me/submissions/fcef0f1e-d6d2-4ee1-97b8-b3fc2274c762

import Definitions.hex_fe.hex_b6.Def_UnionClosedWojcik
import Theorems.hex_7f.hex_54.Thm_UnionClosedWojcik_sumPow2_supporting_line

open UnionClosedWojcik in
theorem solution (r t k : Nat) (ht : t < r) (_hk : k < 2 ^ t)
    (ds : List Nat) (hlen : ds.length = 2 ^ t + k) (hpack : sumPow2 ds ≤ 2 ^ r - 1) :
    sumExp ds + 2 * k + 1 ≤ (2 ^ t + k) * (r - t) := by
  let q := r - t - 1
  have hqr : q + (t + 1) = r := by omega
  have hline := sumPow2_supporting_line q ds
  rw [hlen] at hline
  have h2r : 2 ^ r = 2 ^ (t + 1) * 2 ^ q := by
    rw [← Nat.pow_add, Nat.add_comm, hqr]
  have h2t1 : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ]; omega
  have hstrict : (2 ^ t + k) * 2 ^ q + sumExp ds * 2 ^ q <
      (2 * 2 ^ t + (2 ^ t + k) * q) * 2 ^ q := by
    have h2r_pos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    have hlt_pack : sumPow2 ds < 2 ^ r := by omega
    have hR : (2 * 2 ^ t + (2 ^ t + k) * q) * 2 ^ q = 2 ^ r + (2 ^ t + k) * q * 2 ^ q := by
      rw [Nat.add_mul, ← h2t1, ← h2r]
    rw [hR]
    omega
  have hcomb : ((2 ^ t + k) + sumExp ds) * 2 ^ q < (2 * 2 ^ t + (2 ^ t + k) * q) * 2 ^ q := by
    rw [Nat.add_mul]; exact hstrict
  have hcancel : (2 ^ t + k) + sumExp ds < 2 * 2 ^ t + (2 ^ t + k) * q := by
    by_cases hge : 2 * 2 ^ t + (2 ^ t + k) * q ≤ (2 ^ t + k) + sumExp ds
    · have hbad := Nat.mul_le_mul_right (2 ^ q) hge
      omega
    · omega
  have hmq : (2 ^ t + k) * q + (2 ^ t + k) = (2 ^ t + k) * (r - t) := by
    have hrq : q + 1 = r - t := by omega
    rw [← hrq, Nat.mul_add, Nat.mul_one]
  omega
