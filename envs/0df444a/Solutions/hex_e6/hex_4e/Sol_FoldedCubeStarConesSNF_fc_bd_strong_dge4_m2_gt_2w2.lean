-- Prove2me | solution 1 for FoldedCubeStarConesSNF.fc_bd_strong_dge4_m2_gt_2w2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:21:58.866619+00:00
-- url     : https://prove2.me/submissions/95d9792d-6f39-44e9-8f7a-cce3bfc8be79

import Theorems.hex_87.hex_4c.Thm_FoldedCubeStarConesSNF_strong_dge4_base
import Theorems.hex_cb.hex_35.Thm_FoldedCubeStarConesSNF_strong_dge4_core

open FoldedCubeStarConesSNF

theorem solution (d m : Nat) (hd : 4 ≤ d) (hm : 2 ≤ m) :
    2 * ((d + 2) * (d + 2) * m - (d + 3) * (d + 3)) < 2 ^ d * ((d + 1) * (m - 1) - 2) := by
  have hcore : 2 * ((d + 2) * (d + 2)) < 2 ^ d * (d + 1) := strong_dge4_core d hd
  have hbase : 2 * (2 * ((d + 2) * (d + 2)) - (d + 3) * (d + 3)) < 2 ^ d * (d - 1) := strong_dge4_base d hd
  have hslope : (2 * ((d + 2) * (d + 2))) * (m - 2) ≤ (2 ^ d * (d + 1)) * (m - 2) :=
    Nat.mul_le_mul_right (m - 2) (Nat.le_of_lt hcore)
  have hlhs : 2 * ((d + 2) * (d + 2) * m - (d + 3) * (d + 3)) =
      2 * (2 * ((d + 2) * (d + 2)) - (d + 3) * (d + 3)) + (2 * ((d + 2) * (d + 2))) * (m - 2) := by
    have hm2 : m = (m - 2) + 2 := by omega
    have h1 : (d + 3) * (d + 3) ≤ 2 * ((d + 2) * (d + 2)) := by
      have ha : (d + 2) * (d + 2) = d * d + 4 * d + 4 := by rw [Nat.add_mul d 2, Nat.mul_add d d 2]; omega
      have hb : (d + 3) * (d + 3) = d * d + 6 * d + 9 := by rw [Nat.add_mul d 3, Nat.mul_add d d 3]; omega
      omega
    have h1a : (d + 2) * (d + 2) * m = (d + 2) * (d + 2) * (m - 2) + 2 * ((d + 2) * (d + 2)) := by
      calc (d + 2) * (d + 2) * m
          = (d + 2) * (d + 2) * ((m - 2) + 2) := congrArg ((d + 2) * (d + 2) * ·) hm2
        _ = (d + 2) * (d + 2) * (m - 2) + (d + 2) * (d + 2) * 2 := Nat.mul_add _ _ 2
        _ = (d + 2) * (d + 2) * (m - 2) + 2 * ((d + 2) * (d + 2)) := by rw [Nat.mul_comm ((d + 2) * (d + 2)) 2]
    have hsub : (d + 2) * (d + 2) * m - (d + 3) * (d + 3) =
        (d + 2) * (d + 2) * (m - 2) + (2 * ((d + 2) * (d + 2)) - (d + 3) * (d + 3)) := by omega
    rw [hsub, Nat.mul_add 2 ((d + 2) * (d + 2) * (m - 2)), ← Nat.mul_assoc 2 ((d + 2) * (d + 2)) (m - 2)]
    omega
  have hrhs : 2 ^ d * ((d + 1) * (m - 1) - 2) =
      2 ^ d * (d - 1) + (2 ^ d * (d + 1)) * (m - 2) := by
    have hm1 : m - 1 = (m - 2) + 1 := by omega
    rw [hm1, Nat.mul_add (d + 1) (m - 2) 1, Nat.mul_one]
    have hsub : (d + 1) * (m - 2) + (d + 1) - 2 = (d - 1) + (d + 1) * (m - 2) := by omega
    rw [hsub, Nat.mul_add, Nat.mul_assoc (2 ^ d) (d + 1) (m - 2)]
  omega
