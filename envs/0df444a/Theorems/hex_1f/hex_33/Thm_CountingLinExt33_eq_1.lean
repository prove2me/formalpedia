-- Prove2me | Theorems.hex_1f.hex_33.Thm_CountingLinExt33_eq_1
-- name    : CountingLinExt33.eq_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T03:16:39.134816+00:00
-- url     : https://prove2.me/theorems/1f3344e7-1395-57c0-8ac8-292cb9888392
-- title:
--   (1) — $\ell+1\le 2^{\ell}(3/4)^{\ell-1}$ for $\ell\ge 1$
-- statement:
--   For every integer $\ell\ge 1$,
--   $$\ell+1\le 2^{\ell}\Bigl(\frac34\Bigr)^{\ell-1},$$
--   with equality for $\ell\in\{1,2\}$.
-- source:
--   Keigo Oka, Counting Linear Extensions Faster than 2^n, STOC 2027 submission #725 (manuscript dated October 26, 2026; sha256 39412ca8…f151825), equation (1), p. 3

import Mathlib

namespace CountingLinExt33

theorem eq_1 (l : ℕ) (hl : 1 ≤ l) :
    ((l : ℝ) + 1 ≤ 2 ^ l * (3 / 4 : ℝ) ^ (l - 1)) ∧
    (l = 1 ∨ l = 2 → (l : ℝ) + 1 = 2 ^ l * (3 / 4 : ℝ) ^ (l - 1)) := by sorry

end CountingLinExt33
