-- Prove2me | solution 2 for OddPerfectNumber.s3_29_not_dvd_59sq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:53:27.686743+00:00
-- url     : https://prove2.me/submissions/457ddd0b-8aa0-43d6-980b-113348d70c36

import Mathlib
theorem solution :
    ¬ 59 ^ 2 ∣ ∑ i ∈ Finset.range 29, 3 ^ i := by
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
