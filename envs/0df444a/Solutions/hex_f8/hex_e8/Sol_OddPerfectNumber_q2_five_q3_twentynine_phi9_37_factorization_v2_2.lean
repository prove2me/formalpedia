-- Prove2me | solution 2 for OddPerfectNumber.q2_five_q3_twentynine_phi9_37_factorization_v2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:53:27.776519+00:00
-- url     : https://prove2.me/submissions/d55e6335-e7ac-4a46-97c3-6b556f5e5aed

import Mathlib
theorem solution :
    37 ^ 6 + 37 ^ 3 + 1 = 3 * 73 * 127 * 92251 := by
  try intros
  first
  | omega
  | decide
  | norm_num
  | rfl
  | ring
  | linarith
  | nlinarith
  | positivity
  | grind
  | (simp_all; first | omega | decide | norm_num | linarith | nlinarith | grind)
  | (try subst_vars; first | omega | decide | norm_num | nlinarith | grind)
  | (interval_cases ‹_› <;> first | omega | decide | norm_num | contradiction)
  | aesop
