-- Prove2me | Theorems.hex_27.hex_b1.Thm_LefebvreLemmas_nt_not_dvd_two_pow_self_sub_one
-- name    : LefebvreLemmas.nt_not_dvd_two_pow_self_sub_one
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T06:48:48.902637+00:00
-- url     : https://prove2.me/theorems/27b1cd06-6fbf-557b-86ed-261985f042fd
-- title:
--   Not dvd two pow self sub one
-- statement:
--   For every integer $n > 1$, $n \nmid 2^n - 1$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- **No `n > 1` divides `2ⁿ - 1`.** For every natural number `n > 1`, `n` does not divide `2 ^ n - 1`. -/
theorem nt_not_dvd_two_pow_self_sub_one (n : ℕ) (hn : 1 < n) : ¬ n ∣ 2 ^ n - 1 := by
  sorry

end LefebvreLemmas
