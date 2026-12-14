-- Prove2me | solution 2 for OddPerfectNumber.s3_53_not_dvd_107sq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:53:27.783759+00:00
-- url     : https://prove2.me/submissions/4dc1ded8-8254-473d-b3c6-79e557ce47a2

import Mathlib
theorem solution :
    ¬ 107 ^ 2 ∣ ∑ i ∈ Finset.range 53, 3 ^ i := by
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
