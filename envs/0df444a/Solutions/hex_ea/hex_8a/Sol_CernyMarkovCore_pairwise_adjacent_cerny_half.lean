-- Prove2me | solution 1 for CernyMarkovCore.pairwise_adjacent_cerny_half
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:39:42.14637+00:00
-- url     : https://prove2.me/submissions/bf94b4c7-b072-4e27-8bdd-d5d6ea1ef9ae

import Definitions.hex_60.hex_d5.Def_CernyMarkovCore_93YRKE

open CernyMarkovCore

theorem solution (n : Int) :
    cernyFullNum6 n 1 2 - binom3x6 n * 2 * 2 = 6 * (n - 1) * (n - 1) := by
  dsimp only [cernyFullNum6, binom3x6, binom2x2]
  have h1 : 3 * ((n - 1) * (n - 1 - 1)) * 1 * 2 = 6 * (n - 1) * (n - 2) := by
    have : n - 1 - 1 = n - 2 := by omega
    rw [this, Int.mul_one, Int.mul_comm _ 2, ← Int.mul_assoc]
    have h23 : (2 : Int) * 3 = 6 := rfl
    rw [h23, ← Int.mul_assoc]
  have h2 : 6 * (n - 1) * 1 * 1 = 6 * (n - 1) := by rw [Int.mul_one, Int.mul_one]
  rw [h1, h2]
  have h3 : 6 * (n - 1) * (n - 2) + 6 * (n - 1) = 6 * (n - 1) * (n - 1) := by
    calc 6 * (n - 1) * (n - 2) + 6 * (n - 1)
        = 6 * (n - 1) * (n - 2) + 6 * (n - 1) * 1 := by rw [Int.mul_one]
      _ = 6 * (n - 1) * ((n - 2) + 1) := (Int.mul_add _ _ _).symm
      _ = 6 * (n - 1) * (n - 1) := by
          have : n - 2 + 1 = n - 1 := by omega
          rw [this]
  omega
