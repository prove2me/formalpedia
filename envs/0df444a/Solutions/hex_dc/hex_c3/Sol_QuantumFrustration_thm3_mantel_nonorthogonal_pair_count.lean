-- Prove2me | solution 1 for QuantumFrustration.thm3_mantel_nonorthogonal_pair_count
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:35:58.602964+00:00
-- url     : https://prove2.me/submissions/c4043a5c-245d-403f-aac5-294d4608f27e

import Definitions.hex_4a.hex_fc.Def_QuantumFrustrationCore_9S9R8C

open QuantumFrustration QuantumFrustration.ZEis QuantumFrustration.ZCyc8

theorem solution (m : Int) :
    let r := 2 * m
    8 * (m * (2 * m - 1) - m * m) = 2 * r * (r - 2) := by
  dsimp only
  simp only [Int.mul_sub, Int.mul_one]
  have c1 : 2 * (2 * m) * (2 * m) = 8 * (m * m) := by
    have h1 : 2 * (2 * m) = 4 * m := by omega
    rw [h1, Int.mul_assoc, Int.mul_comm m (2 * m), Int.mul_assoc, ← Int.mul_assoc 4 2]; rfl
  have c2 : m * (2 * m) = 2 * (m * m) := by
    rw [Int.mul_comm m (2 * m), Int.mul_assoc]
  omega
