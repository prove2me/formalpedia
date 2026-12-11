-- Prove2me | solution 1 for QuantumBiologicalClocks.T07_above_zeno_ep_overdamped
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:13:54.249729+00:00
-- url     : https://prove2.me/submissions/b7b3375b-05b5-44de-9b88-e311c7caccca

import Theorems.hex_0a.hex_22.Thm_QuantumBiologicalClocks_diff_of_sq

open QuantumBiologicalClocks

theorem solution (Om S two_gp : Int)
    (hOm : 0 < Om) (hEP : S + 8 * Om < two_gp) :
    64 * Om * Om - (S - two_gp) * (S - two_gp) < 0 := by
  have hsq : (two_gp - S) * (two_gp - S) - (8 * Om) * (8 * Om)
      = ((two_gp - S) - 8 * Om) * ((two_gp - S) + 8 * Om) := (diff_of_sq (two_gp - S) (8 * Om)).symm
  have hpos : 0 < ((two_gp - S) - 8 * Om) * ((two_gp - S) + 8 * Om) :=
    Int.mul_pos (by omega) (by omega)
  have heq : (S - two_gp) * (S - two_gp) = (two_gp - S) * (two_gp - S) := by
    have : S - two_gp = -(two_gp - S) := by omega
    rw [this, Int.neg_mul, Int.mul_neg, Int.neg_neg]
  have h64 : (8 * Om) * (8 * Om) = 64 * Om * Om := by
    rw [Int.mul_assoc, Int.mul_left_comm Om 8 Om, ← Int.mul_assoc, ← Int.mul_assoc]; rfl
  omega
