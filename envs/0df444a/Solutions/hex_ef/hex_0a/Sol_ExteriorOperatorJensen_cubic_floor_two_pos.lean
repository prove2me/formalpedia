-- Prove2me | solution 1 for ExteriorOperatorJensen.cubic_floor_two_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T21:06:35.037529+00:00
-- url     : https://prove2.me/submissions/d9f67f3c-3410-4458-8227-2c032264de3e

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open ExteriorOperatorJensen

theorem solution (a b M : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hM : a + b ≤ M) :
    6 * ((a + b) * (a * b)) ≤ M * ((a + b) * (a + b) + a * a + b * b) := by
  have h1 : 0 ≤ (a + b) * (a + b) + a * a + b * b := by positivity
  have h2 : 6 * ((a + b) * (a * b)) ≤ (a + b) * ((a + b) * (a + b) + a * a + b * b) := by
    nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a - b)), mul_nonneg ha (sq_nonneg (a-b)), mul_nonneg hb (sq_nonneg (a-b))]
  nlinarith [mul_le_mul_of_nonneg_right hM h1]
