-- Prove2me | solution 1 for QuantumCoherenceGeometry.correlated_coherence_4x2_exact_saturation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T12:23:36.862345+00:00
-- url     : https://prove2.me/submissions/a13d304a-b5fe-4f69-9dba-f6f08bd6b75b

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Ring.Int

theorem solution (m : Int) (hm : 1 ≤ m) :
    let p00 := (8 : Int); let p01 := (4 : Int)
    let p10 := (7 : Int); let p11 := (1 : Int)
    let p20 := (6 : Int); let p21 := (2 : Int)
    let p30 := (3 : Int); let p31 := (1 : Int)
    -- Exact row marginals (32*q_H = [12, 8, 8, 4]) and column marginals (32*c_H = [24, 8]):
    m * (p00 + p01) = 12 * m ∧ m * (p10 + p11) = 8 * m ∧
    m * (p20 + p21) = 8 * m ∧ m * (p30 + p31) = 4 * m ∧
    m * (p00 + p10 + p20 + p30) = 24 * m ∧ m * (p01 + p11 + p21 + p31) = 8 * m ∧
    -- Exact entrywise L^1 distance via Int.natAbs against 32*(q_H x c_H) = [[9,3],[6,2],[6,2],[3,1]]:
    8 * (m * ((Int.natAbs (p00 - 9) : Int) + (Int.natAbs (p01 - 3) : Int) +
              (Int.natAbs (p10 - 6) : Int) + (Int.natAbs (p11 - 2) : Int) +
              (Int.natAbs (p20 - 6) : Int) + (Int.natAbs (p21 - 2) : Int) +
              (Int.natAbs (p30 - 3) : Int) + (Int.natAbs (p31 - 1) : Int))) = 32 * m ∧
    -- ALL 8 sorted prefix sums of 3*P (in 96*m-ths) <= sorted prefix sums of 96*(p_H x c_H)
    -- (sorted 3*P = [24, 21, 18, 12, 9, 6, 3, 3]; sorted 96*(p_H x c_H) = [24, 24, 24, 8, 8, 8, 0, 0]):
    m * (3 * p00) ≤ m * 24 ∧
    m * (3 * p00 + 3 * p10) ≤ m * (24 + 24) ∧
    m * (3 * p00 + 3 * p10 + 3 * p20) ≤ m * (24 + 24 + 24) ∧
    m * (3 * p00 + 3 * p10 + 3 * p20 + 3 * p01) ≤ m * (24 + 24 + 24 + 8) ∧
    m * (3 * p00 + 3 * p10 + 3 * p20 + 3 * p01 + 3 * p30) ≤ m * (24 + 24 + 24 + 8 + 8) ∧
    m * (3 * p00 + 3 * p10 + 3 * p20 + 3 * p01 + 3 * p30 + 3 * p21) ≤ m * (24 + 24 + 24 + 8 + 8 + 8) ∧
    m * (3 * p00 + 3 * p10 + 3 * p20 + 3 * p01 + 3 * p30 + 3 * p21 + 3 * p11) ≤ m * (24 + 24 + 24 + 8 + 8 + 8 + 0) ∧
    m * (3 * p00 + 3 * p10 + 3 * p20 + 3 * p01 + 3 * p30 + 3 * p21 + 3 * p11 + 3 * p31) = m * (24 + 24 + 24 + 8 + 8 + 8 + 0 + 0) := by
  intro p00 p01 p10 p11 p20 p21 p30 p31
  simp only [p00,p01,p10,p11,p20,p21,p30,p31]
  norm_num [Int.natAbs]
  repeat' apply And.intro
  all_goals nlinarith
