-- Prove2me | solution 1 for FeigeMatrix.two_vec_all_d_collapse_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:27:55.144004+00:00
-- url     : https://prove2.me/submissions/3b8c9433-5258-4ec3-bbc7-10bddbc7f205

import Definitions.hex_d8.hex_b0.Def_FeigeMatrix_9B98XN

open FeigeMatrix

theorem solution (d M lam c A B : Int)
    (hAB : 0 < A + B)
    (hint : lam * A * B <= M * (A + B))
    (hconv : (lam * c - d * M) * (A + B) <= lam * A * B) :
    lam * c <= (d + 1) * M := by
  have h1 : (lam * c - d * M) * (A + B) <= M * (A + B) := Int.le_trans hconv hint
  have h2 : (lam * c - (d + 1) * M) * (A + B) <= 0 := by
    have : (lam * c - (d + 1) * M) * (A + B) =
        (lam * c - d * M) * (A + B) - M * (A + B) := by
      rw [← Int.sub_mul]
      have hdm : lam * c - d * M - M = lam * c - (d + 1) * M := by
        rw [Int.add_mul, Int.one_mul]; omega
      rw [hdm]
    omega
  if hle : lam * c <= (d + 1) * M then
    exact hle
  else
    have hpos : 0 < lam * c - (d + 1) * M := by omega
    have hprod : 0 < (lam * c - (d + 1) * M) * (A + B) := Int.mul_pos hpos hAB
    omega
