-- Prove2me | solution 2 for WorkbookSource.problem_15540
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:28:59.575238+00:00
-- url     : https://prove2.me/submissions/b60ddec8-5a74-4786-bdcd-1c6197b86360

import Mathlib
open Real Nat
theorem solution : (2^3 ≡ 1 [MOD 7]) ∧ (2^348 ≡ 1 [MOD 7]) ∧ (2^349 ≡ 2 [MOD 7]) := by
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
