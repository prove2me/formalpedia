-- Prove2me | solution 2 for WorkbookSource.problem_53641
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:24:05.496321+00:00
-- url     : https://prove2.me/submissions/14fd15fa-3a10-4c45-a061-5e0299996d4d

import Mathlib
open Real Nat
theorem solution :
  (5^400) % 19 = 17 := by
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; try ring; try abel)
  | (field_simp; ring)
  | (ext; simp)
  | grind
  | aesop
