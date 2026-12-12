-- Prove2me | solution 1 for SubtractionSolitonCore.phase1_diagonal_cubic_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:54:59.524966+00:00
-- url     : https://prove2.me/submissions/b5465d98-cb67-409e-a9e7-a1a2b8ff0203

import Definitions.hex_af.hex_8a.Def_SubtractionSolitonCore_9KNB78

open SubtractionSolitonCore

theorem solution (k : Int) :
    phase1PreperiodP k 0 k = 2 * k * k * k - k * k - 2 * k - 2 ∧
    k * (2 * k - 1) - 1 = 2 * k * k - k - 1 := by
  unfold phase1PreperiodP
  constructor
  · have h0 : (k - 1) * 0 * (4 * k * k - 1) = 0 := by simp
    rw [h0, Int.zero_add]
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_one]
    have ha : (k * k) * (2 * k) = 2 * k * k * k := by
      rw [Int.mul_comm (k * k) (2 * k), ← Int.mul_assoc (2 * k) k k]
    rw [ha]; omega
  · rw [Int.mul_sub, Int.mul_one, ← Int.mul_assoc, Int.mul_comm k 2]
