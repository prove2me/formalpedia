-- Prove2me | Theorems.hex_26.hex_1a.Thm_LefebvreLemmas_nt_div_gcd_dvd_choose
-- name    : LefebvreLemmas.nt_div_gcd_dvd_choose
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T06:48:43.503484+00:00
-- url     : https://prove2.me/theorems/261a7a82-3e6c-5de8-8481-9eac9f93966f
-- title:
--   Div gcd dvd choose
-- statement:
--   For all integers $n \ge 1$ and $k \ge 0$, $\dfrac{n}{\gcd(n,k)} \mid \binom{n}{k}$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- **`n / gcd(n, k)` divides `C(n, k)`.** For `n ≥ 1` and every `k`, `n / gcd(n, k) ∣ C(n, k)`; in particular `n ∣ C(n, k)` when `gcd(n, k) = 1`. -/
theorem nt_div_gcd_dvd_choose (n k : ℕ) (hn : 0 < n) : n / Nat.gcd n k ∣ n.choose k := by
  sorry

end LefebvreLemmas
