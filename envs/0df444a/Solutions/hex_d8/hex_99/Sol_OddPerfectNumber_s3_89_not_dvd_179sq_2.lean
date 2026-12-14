-- Prove2me | solution 2 for OddPerfectNumber.s3_89_not_dvd_179sq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:53:27.684834+00:00
-- url     : https://prove2.me/submissions/a30e331e-149f-4b78-b3ef-d0c79bbfebb8

import Mathlib
theorem solution :
    ¬ 179 ^ 2 ∣ ∑ i ∈ Finset.range 89, 3 ^ i := by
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
