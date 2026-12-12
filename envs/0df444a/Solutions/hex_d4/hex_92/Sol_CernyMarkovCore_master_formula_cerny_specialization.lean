-- Prove2me | solution 1 for CernyMarkovCore.master_formula_cerny_specialization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:38:18.181854+00:00
-- url     : https://prove2.me/submissions/181235c0-ddbc-4da2-87d5-7500128d70aa

import Definitions.hex_60.hex_d5.Def_CernyMarkovCore_93YRKE

open CernyMarkovCore

theorem solution (n p Q : Int) :
    masterPoly6 (n - 1) 0 p Q = Q * cernyFullNum6 n p Q := by
  dsimp only [masterPoly6, cernyFullNum6, binom3x6, binom2x2]
  have h1 : n - 1 + 1 = n := by omega
  have h2 : ((0 : Int) + 2) * (0 + 2 - 1) * (0 + 2 - 2) = 0 := rfl
  have h3 : (0 : Int) * ((n - 1) * (n - 1) + 1) = 0 := Int.zero_mul _
  have h4 : (0 : Int) * 0 + 2 * 0 + 2 = 2 := rfl
  rw [h1, h2, h3, h4]
  simp only [Int.zero_mul, Int.add_zero, Int.sub_zero, Int.mul_add]
  have t1 : Q * (n * (n - 1) * (n - 2) * Q * Q) = n * (n - 1) * (n - 2) * Q * Q * Q := by
    rw [Int.mul_comm Q]
  have t2 : Q * (3 * ((n - 1) * (n - 1 - 1)) * p * Q) = 3 * ((n - 1) * (n - 1 - 1)) * p * Q * Q := by
    rw [Int.mul_comm Q]
  have t3 : Q * (6 * (n - 1) * p * p) = 3 * ((n - 1) * 2) * p * p * Q := by
    rw [Int.mul_comm Q]
    have : 3 * ((n - 1) * 2) = 6 * (n - 1) := by
      rw [Int.mul_comm (n - 1) 2, ← Int.mul_assoc]; rfl
    rw [this]
  rw [t1, t2, t3]
