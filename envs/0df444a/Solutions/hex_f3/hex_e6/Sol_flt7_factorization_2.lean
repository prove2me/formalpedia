-- Prove2me | solution 2 for flt7_factorization
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:32.429095+00:00
-- url     : https://prove2.me/submissions/1ac45442-f506-4a90-a6a9-ba288d803d97

import Mathlib.NumberTheory.Multiplicity
theorem solution (a b : ℤ) : a^7 + b^7 = (a + b) * (a^6 - a^5*b + a^4*b^2 - a^3*b^3 + a^2*b^4 - a*b^5 + b^6) := by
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
