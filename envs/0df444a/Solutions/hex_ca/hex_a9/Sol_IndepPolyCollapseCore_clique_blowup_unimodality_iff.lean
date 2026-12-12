-- Prove2me | solution 1 for IndepPolyCollapseCore.clique_blowup_unimodality_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T08:10:10.12065+00:00
-- url     : https://prove2.me/submissions/b67d7556-5194-4f82-bb41-f6bd1eb6b5b3

import Mathlib
theorem solution (c0 c1 c2 r : Int)
    (hr : 0 < r) :
    (c0 > c1 * r ∧ c1 * r < c2 * (r * r)) ↔
    (c2 * r > c1 ∧ c1 * r < c0) := by
  have h : c1 * r < c2 * (r * r) ↔ c1 < c2 * r := by
    rw [show c2 * (r * r) = (c2 * r) * r by ring]
    exact mul_lt_mul_iff_left₀ hr
  rw [h]; tauto
