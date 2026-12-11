-- Prove2me | solution 1 for Z2LgtPetzWilsonV2.creutz_ratio_exact_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:23:25.744057+00:00
-- url     : https://prove2.me/submissions/ba1738b3-ef3e-47b6-8d61-044c0338ae19

import Definitions.hex_32.hex_8b.Def_Z2LgtPetzWilsonV2_9GV8T9

open Z2LgtPetzWilsonV2

theorem solution (sigma muH muV gamma R T : Int) :
    creutzRatio sigma muH muV gamma R T = sigma := by
  unfold creutzRatio negLogW
  have hA :
      sigma * R * T + sigma * (R - 1) * (T - 1) -
      sigma * R * (T - 1) - sigma * (R - 1) * T = sigma := by
    have p1 : sigma * (R - 1) = sigma * R - sigma := by
      rw [Int.mul_sub, Int.mul_one]
    have p2 : sigma * R * (T - 1) = sigma * R * T - sigma * R := by
      rw [Int.mul_sub, Int.mul_one]
    have p3 : (sigma * R - sigma) * (T - 1) =
        (sigma * R * T - sigma * R) - (sigma * T - sigma) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_one, Int.mul_sub, Int.mul_one]
    have p4 : (sigma * R - sigma) * T = sigma * R * T - sigma * T := by
      rw [Int.sub_mul]
    rw [p1, p2, p3, p4]
    omega
  have hH : 2 * muH * (R - 1) = 2 * muH * R - 2 * muH := by
    rw [Int.mul_sub, Int.mul_one]
  have hV : 2 * muV * (T - 1) = 2 * muV * T - 2 * muV := by
    rw [Int.mul_sub, Int.mul_one]
  rw [hH, hV]
  omega
