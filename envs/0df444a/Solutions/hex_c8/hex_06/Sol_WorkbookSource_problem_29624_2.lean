-- Prove2me | solution 2 for WorkbookSource.problem_29624
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:28:58.835273+00:00
-- url     : https://prove2.me/submissions/ec28f071-b601-47ff-890d-738fb110bb17

import Mathlib
open Real Nat
theorem solution : 3 ∣ 111 := by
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
