-- Prove2me | solution 2 for WorkbookSource.problem_7425
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:07.125877+00:00
-- url     : https://prove2.me/submissions/817c6736-8d1d-4245-9802-a4d8cc228210

import Mathlib
open Real Nat
theorem solution : Finset.card (Finset.filter (λ x => x % 7 = 2) (Finset.Icc 1000 2000)) = 143 := by
  first
  | rfl
  | omega
  | ring
  | norm_num
  | simp
  | simp_all
  | (simp_all; try omega; try ring)
  | (ext; simp)
  | grind
  | aesop
