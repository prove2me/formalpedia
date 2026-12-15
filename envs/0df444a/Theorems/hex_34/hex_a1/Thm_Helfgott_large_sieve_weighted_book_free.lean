-- Prove2me | Theorems.hex_34.hex_a1.Thm_Helfgott_large_sieve_weighted_book_free
-- name    : Helfgott.large_sieve_weighted_book_free
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-15T14:23:36.491829+00:00
-- url     : https://prove2.me/theorems/34a1df67-65b0-5e2a-977a-19938a505153
-- title:
--   Helfgott.large_sieve_weighted_book (gamma-free clone)
-- statement:
--   Gamma-safe clone of Helfgott.large_sieve_weighted_book. The statement is unchanged; only the non-gamma numerical-numerics import is replaced by the gamma-free clone, so the theorem can be imported alongside the gamma numerical module.
-- source:
--   Automated gamma-free clone of Helfgott.large_sieve_weighted_book

import Mathlib
import Definitions.hex_70.hex_57.Def_V2T33_TIIDefs2_free
open Real Finset MeasureTheory

namespace Helfgott

/-- **The large sieve with weights** (Montgomery–Vaughan, Mathematika 20 (1973), (1.6)). -/
theorem large_sieve_weighted_book_free {ι : Type*} (s : Finset ι) (α δ : ι → ℝ)
    (hδ : ∀ r ∈ s, 0 < δ r)
    (hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → δ r ≤ |(α r - α r') - round (α r - α r')|)
    (M N : ℕ) (a : ℕ → ℂ) :
    ∑ r ∈ s, ((N : ℝ) + 3 / 2 * (δ r)⁻¹)⁻¹ *
        ‖∑ n ∈ Ioc M (M + N), a n * Helfgott.ebook (α r * n)‖ ^ 2 ≤
      ∑ n ∈ Ioc M (M + N), ‖a n‖ ^ 2 := by sorry

end Helfgott
