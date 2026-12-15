-- Prove2me | Theorems.hex_2b.hex_23.Thm_Helfgott_sum_log_sq_primes_le_book_free
-- name    : Helfgott.sum_log_sq_primes_le_book_free
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-15T16:25:29.708211+00:00
-- url     : https://prove2.me/theorems/2b234cbb-ccf3-5086-b0ff-a667e9c9c184
-- title:
--   Helfgott.sum_log_sq_primes_le_book (gamma-free clone)
-- statement:
--   Gamma-safe clone of Helfgott.sum_log_sq_primes_le_book. The statement is unchanged; only the non-gamma numerical-numerics import is replaced by the gamma-free clone, so the theorem can be imported alongside the gamma numerical module.
-- source:
--   Automated gamma-free clone of Helfgott.sum_log_sq_primes_le_book

import Mathlib
import Definitions.hex_70.hex_57.Def_V2T33_TIIDefs2_free
open Real Finset

namespace Helfgott

/-- **[H, (2.19)]**: `∑_{y/2 < p ≤ y} (log p)² ≤ ½ y log y` for `y ≥ 2·10⁶`. -/
theorem sum_log_sq_primes_le_book_free {y : ℝ} (hy : 2e6 ≤ y) :
    ∑ p ∈ (Ioc ⌊y / 2⌋₊ ⌊y⌋₊).filter Nat.Prime, Real.log p ^ 2 ≤ 1 / 2 * y * Real.log y := by sorry

end Helfgott
