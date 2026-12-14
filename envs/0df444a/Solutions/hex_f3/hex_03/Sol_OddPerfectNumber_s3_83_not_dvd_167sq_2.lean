-- Prove2me | solution 2 for OddPerfectNumber.s3_83_not_dvd_167sq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:53:27.989725+00:00
-- url     : https://prove2.me/submissions/2b20277a-e048-4c87-98dc-32138a243c5a

import Mathlib
theorem solution :
    ¬ 167 ^ 2 ∣ ∑ i ∈ Finset.range 83, 3 ^ i := by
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
