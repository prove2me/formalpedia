-- Prove2me | Theorems.hex_29.hex_03.Thm_BramsonQueueing_Classical_PF_tsum_pi_prod
-- name    : BramsonQueueing.Classical.PF.tsum_pi_prod
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:08:50.868516+00:00
-- url     : https://prove2.me/theorems/29033e1c-fce7-431c-b2b8-912d375e90e9
-- title:
--   Sum of a product over a finite product of countable sets
-- statement:
--   Let $J$ be a finite index set and, for each $j\in J$, let $f_j:S_j\to[0,\infty]$ be a function on a countable set $S_j$. Then
--
--   $$\sum_{x\in\prod_j S_j}\ \prod_{j\in J}f_j(x_j)=\prod_{j\in J}\ \sum_{a\in S_j}f_j(a),$$
--
--   in the extended nonnegative reals.
--
--   This is the elementary summation identity behind normalization of product-form distributions such as (2.53) and (2.56) in Bramson, Chapter 2.
-- source:
--   Bramson, Stability of Queueing Networks (LNM 1950, 2008), Ch. 2, normalization of (2.53)/(2.56), p. 45 and p. 47 (PDF pp. 53, 55)

import Mathlib

open scoped NNReal ENNReal
namespace BramsonQueueing.Classical

theorem PF.tsum_pi_prod {J : Type*} [Fintype J] [DecidableEq J] {S : J → Type*}
    [∀ j, Countable (S j)] (f : ∀ j, S j → ℝ≥0∞) :
    ∑' x : (∀ j, S j), ∏ j, f j (x j) = ∏ j, ∑' a, f j a := by sorry

end BramsonQueueing.Classical
