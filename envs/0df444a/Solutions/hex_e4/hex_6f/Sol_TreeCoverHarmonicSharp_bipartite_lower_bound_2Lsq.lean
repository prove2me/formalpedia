-- Prove2me | solution 1 for TreeCoverHarmonicSharp.bipartite_lower_bound_2Lsq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:05:17.428659+00:00
-- url     : https://prove2.me/submissions/7a568307-0b71-477e-bbd3-348dbfc29f57

import Definitions.hex_59.hex_58.Def_TreeCoverHarmonicSharp_8QCSM9
import Theorems.hex_39.hex_b5.Thm_TreeCoverHarmonicSharp_L_mul_sumUpTo_ge_triSum
import Theorems.hex_bc.hex_25.Thm_TreeCoverHarmonicSharp_two_mul_triSum

open TreeCoverHarmonicSharp

theorem solution (m L : Nat) (hm : 1 ≤ m) (d : Nat → Nat)
    (hcov : ∀ j, j < m → j + 1 ≤ L * d j)
    (hbud : sumUpTo d m ≤ L * m) :
    m + 1 ≤ 2 * L * L := by
  have h1 : triSum m ≤ L * sumUpTo d m := L_mul_sumUpTo_ge_triSum L d m hcov
  have h2 : L * sumUpTo d m ≤ L * (L * m) := Nat.mul_le_mul_left L hbud
  have h3 : triSum m ≤ L * (L * m) := Nat.le_trans h1 h2
  have h4 : 2 * triSum m ≤ 2 * (L * (L * m)) := Nat.mul_le_mul_left 2 h3
  rw [two_mul_triSum] at h4
  have heq : 2 * (L * (L * m)) = m * (2 * L * L) := by
    rw [Nat.mul_comm L m, ← Nat.mul_assoc L m L, Nat.mul_comm L m]
    rw [Nat.mul_assoc m L L, Nat.mul_comm 2 (m * (L * L))]
    rw [Nat.mul_assoc m (L * L) 2, Nat.mul_comm (L * L) 2, ← Nat.mul_assoc 2 L L]
  rw [heq] at h4
  exact Nat.le_of_mul_le_mul_left h4 hm
