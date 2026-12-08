-- Prove2me | solution 2 for WorkbookSource.problem_24835
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:33.819434+00:00
-- url     : https://prove2.me/submissions/ef3381f6-4043-45c9-8353-5f016df16f6d

import Mathlib
open Real Nat
theorem solution (q e : ℕ)
  (h₀ : q = 123456789 * 987654321)
  (h₁ : e = 121932631112635269) :
  q = e := by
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
