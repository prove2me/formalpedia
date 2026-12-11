-- Prove2me | solution 1 for QuantumBirkhoffMSS.thm_laguerre3_at_one
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:39:21.716652+00:00
-- url     : https://prove2.me/submissions/2b897f5c-813c-49d8-8830-9438d154f846

import Definitions.hex_90.hex_f2.Def_QuantumBirkhoffMSS_8KFVAJ

open QuantumBirkhoffMSS

theorem solution (m : Int) :
    m * m * (1 - 3) + 3 * m * (m - 1) - (m - 1) * (m - 2) = -2 := by
  have e1 : m * m * (1 - 3) = -(2 * (m * m)) := by
    have : (1 - 3 : Int) = -2 := by decide
    rw [this, Int.mul_neg, Int.mul_comm (m * m) 2]
  have e2 : 3 * m * (m - 1) = 3 * (m * m) - 3 * m := by
    rw [Int.mul_sub, Int.mul_assoc 3 m m, Int.mul_one]
  have e3 : (m - 1) * (m - 2) = m * m - 3 * m + 2 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_comm m 2]; omega
  rw [e1, e2, e3]; omega
