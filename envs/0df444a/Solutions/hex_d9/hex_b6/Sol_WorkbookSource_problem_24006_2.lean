-- Prove2me | solution 2 for WorkbookSource.problem_24006
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:28:58.875156+00:00
-- url     : https://prove2.me/submissions/126fb6ca-edab-48ef-a3dc-f44672c08e6e

import Mathlib
open Real Nat
theorem solution :
  17 ∣ (3^16 - 2^16) := by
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
