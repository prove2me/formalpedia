-- Prove2me | solution 1 for LatinSquareMOLSSNFCore.t15_srg_complement_dim
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:14:07.178173+00:00
-- url     : https://prove2.me/submissions/b49bb54b-0803-48d6-b6cd-8cca9c50eab1

import Definitions.hex_74.hex_3d.Def_LatinSquareMOLSSNFCore_982R6P

open LatinSquareMOLSSNFCore

theorem solution (n : Nat) (hn : 3 ≤ n) :
    n * n - netRank n = distUnitExp n := by
  unfold netRank distUnitExp
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero => omega
    | succ t =>
      have h1 : (t + 2) * (t + 2) = t * t + 4 * t + 4 := by simp [Nat.add_mul, Nat.mul_add]; omega
      have h2 : 3 * (t + 2) - 2 = 3 * t + 4 := by omega
      have h3 : (t + 2 - 1) * (t + 2 - 2) = t * t + t := by
        have ha : t + 2 - 1 = t + 1 := by omega
        have hb : t + 2 - 2 = t := by omega
        rw [ha, hb]
        simp [Nat.add_mul]
      rw [h1, h2, h3]
      omega
