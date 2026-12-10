-- Prove2me | solution 1 for BassanSimonSkermanSpiro2026.internal_balance
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T03:17:09.224347+00:00
-- url     : https://prove2.me/submissions/85ae72ac-304f-40f3-90ee-48c92df42f85

import Mathlib
theorem solution (m eXL eL : ℝ) (h : m + eL ≠ 0) :
    let p := (m - eXL) / (m + eL)
    p * eXL + p ^ 2 * eL = m * p * (1 - p) := by
  intro p
  simp only [p]
  field_simp
  ring
