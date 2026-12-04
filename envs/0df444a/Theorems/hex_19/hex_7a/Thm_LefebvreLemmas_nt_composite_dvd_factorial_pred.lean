-- Prove2me | Theorems.hex_19.hex_7a.Thm_LefebvreLemmas_nt_composite_dvd_factorial_pred
-- name    : LefebvreLemmas.nt_composite_dvd_factorial_pred
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T06:48:34.632924+00:00
-- url     : https://prove2.me/theorems/197a32e2-f676-59fe-a813-2e7b61bb2838
-- title:
--   Composite dvd factorial pred
-- statement:
--   Let $n > 1$ be composite with $n \ne 4$. Then $n \mid (n-1)!$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- **Composite numbers other than 4 divide `(n - 1)!`.** If `n > 1` is not prime and `n ≠ 4`, then `n ∣ (n - 1)!` (the converse half of Wilson's theorem). -/
theorem nt_composite_dvd_factorial_pred (n : ℕ) (h1 : 1 < n) (hn : ¬ n.Prime) (h4 : n ≠ 4) : n ∣ (n - 1).factorial := by
  sorry

end LefebvreLemmas
