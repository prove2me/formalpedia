-- Prove2me | solution 2 for WorkbookSource.problem_39057
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:28:59.075644+00:00
-- url     : https://prove2.me/submissions/6b65a8a8-6960-499f-928d-6a2eed4fc534

import Mathlib
open Real Nat
theorem solution : ¬(5 ∣ (2^29 + 2^15 + 1)) := by
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | simp
  | simp_all
  | omega
  | linarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
