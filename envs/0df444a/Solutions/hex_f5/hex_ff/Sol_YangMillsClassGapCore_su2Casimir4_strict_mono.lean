-- Prove2me | solution 1 for YangMillsClassGapCore.su2Casimir4_strict_mono
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:34:06.999098+00:00
-- url     : https://prove2.me/submissions/d57f0499-4ad8-43bb-ab6d-77525d29370a

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S

open YangMillsClassGapCore

theorem solution {m n : Nat} (h : m < n) :
    su2Casimir4 m < su2Casimir4 n := by
  unfold su2Casimir4
  have h1 : m + 2 < n + 2 := Nat.add_lt_add_right h 2
  have h2 : m * (m + 2) ≤ m * (n + 2) := Nat.mul_le_mul_left m (Nat.le_of_lt h1)
  have h3 : m * (n + 2) < n * (n + 2) := Nat.mul_lt_mul_of_pos_right h (Nat.succ_pos (n + 1))
  exact Nat.lt_of_le_of_lt h2 h3
