-- Prove2me | solution 2 for WorkbookSource.problem_52474
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:25:12.631484+00:00
-- url     : https://prove2.me/submissions/c728904d-dddf-421c-99cb-11cbaa86a57f

import Mathlib
open Real Nat
theorem solution (x : ℕ → ℝ) (hx: x 1 ≤ x 2 ∧ x 2 ≤ x 3 ∧ x 3 ≤ x 4 ∧ x 4 ≤ x 5 ∧ x 5 ≤ x 6 ∧ x 6 ≤ x 7): x 5 + x 6 + x 7 ≥ 3/7 * (x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7) := by
  first
  | exact le_rfl
  | exact bot_le
  | exact le_top
  | omega
  | linarith
  | norm_num
  | positivity
  | gcongr
  | (simp_all; try omega; try linarith; try positivity; try gcongr)
  | grind
  | aesop
