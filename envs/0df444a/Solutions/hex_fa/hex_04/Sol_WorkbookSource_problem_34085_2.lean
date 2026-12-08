-- Prove2me | solution 2 for WorkbookSource.problem_34085
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:28:59.193673+00:00
-- url     : https://prove2.me/submissions/5f95142f-41f4-4e0b-a589-1ac04fbac68f

import Mathlib
open Real Nat
theorem solution : 2^16 + 1 ≡ 65537 [MOD 2^31 - 1] := by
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
