-- Prove2me | Theorems.hex_1a.hex_f5.Thm_LefebvreLemmas_nt_prime_dvd_pow_sub_pow_sq
-- name    : LefebvreLemmas.nt_prime_dvd_pow_sub_pow_sq
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T06:49:00.47775+00:00
-- url     : https://prove2.me/theorems/1af5f15c-aa02-58cd-b9f4-03be227831fd
-- title:
--   Prime dvd pow sub pow sq
-- statement:
--   Let $p$ be a prime and $a, b \in \mathbb{Z}$. If $p \mid a^p - b^p$, then $p^2 \mid a^p - b^p$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- **`p ∣ aᵖ - bᵖ` forces `p² ∣ aᵖ - bᵖ`.** For a prime `p` and integers `a, b`, if `p ∣ aᵖ - bᵖ` then `p² ∣ aᵖ - bᵖ`. -/
theorem nt_prime_dvd_pow_sub_pow_sq (p : ℕ) (hp : p.Prime) (a b : ℤ) (h : (p : ℤ) ∣ a ^ p - b ^ p) :
    (p : ℤ) ^ 2 ∣ a ^ p - b ^ p := by
  sorry

end LefebvreLemmas
