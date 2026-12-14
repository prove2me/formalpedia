-- Prove2me | solution 2 for OddPerfectNumber.sq_factorization_two
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:53:28.791963+00:00
-- url     : https://prove2.me/submissions/c8391f52-4214-4775-9a1c-394bca1588bc

import Mathlib
theorem solution {m q : Nat} :
    (m ^ 2).factorization q = 2 * m.factorization q := by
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
