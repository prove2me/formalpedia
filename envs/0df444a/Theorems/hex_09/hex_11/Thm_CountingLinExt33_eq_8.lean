-- Prove2me | Theorems.hex_09.hex_11.Thm_CountingLinExt33_eq_8
-- name    : CountingLinExt33.eq_8
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T03:20:58.880105+00:00
-- url     : https://prove2.me/theorems/091171ad-ac00-5d83-9338-38d670c4a7a2
-- title:
--   (8) — $\binom{b+2s+1}{2s+1}\le\binom{n+1}{2s+1}\le\binom{n+1}{k+1}=\frac{n+1}{k+1}\binom nk$ when $k<n/2$
-- statement:
--   Let $n,k,s\ge 0$ be integers with $k<n/2$ and $2s\le k$, and let $b=n-k$. Then
--   $$\binom{b+2s+1}{2s+1}\le\binom{n+1}{2s+1}\le\binom{n+1}{k+1}=\frac{n+1}{k+1}\binom{n}{k}.$$
--
--   **Formalization Note** The last equality is stated as $(k+1)\binom{n+1}{k+1}=(n+1)\binom nk$.
-- source:
--   Keigo Oka, Counting Linear Extensions Faster than 2^n, STOC 2027 submission #725 (manuscript dated October 26, 2026; sha256 39412ca8…f151825), equation (8), p. 6

import Mathlib

namespace CountingLinExt33

theorem eq_8 (n k s : ℕ) (hk : 2 * k < n) (hs : 2 * s ≤ k) :
    Nat.choose (n - k + 2 * s + 1) (2 * s + 1) ≤ Nat.choose (n + 1) (2 * s + 1) ∧
    Nat.choose (n + 1) (2 * s + 1) ≤ Nat.choose (n + 1) (k + 1) ∧
    (k + 1) * Nat.choose (n + 1) (k + 1) = (n + 1) * Nat.choose n k := by sorry

end CountingLinExt33
