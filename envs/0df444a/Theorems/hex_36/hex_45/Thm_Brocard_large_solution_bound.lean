-- Prove2me | Theorems.hex_36.hex_45.Thm_Brocard_large_solution_bound
-- name    : Brocard.large_solution_bound
-- status  : Open
-- author  : @Tariolle
-- created : 2026-12-17T00:55:48.739485+00:00
-- url     : https://prove2.me/theorems/3645e6ee-cfbc-5c5d-b288-0793dd14ee88
-- title:
--   Brocard's equation: every solution of $n!+1=m^2$ has $n<10^6$
-- statement:
--   Let $n$ and $m$ be natural numbers. If
--
--   $$n!+1=m^2,$$
--
--   then $n<10^6$.
--
--   Together with a verified search below $10^6$ (for instance the Berndt–Galway bound $n<10^9$), this settles Brocard's problem: the only solutions are $n=4,5,7$.
--
--   **Formalization Note** Natural numbers, `Nat.factorial`, and $10^6$ written as `10 ^ 6`.
-- source:
--   F. Tariolle, A Lean Proof of the Brocard–Ramanujan Conjecture, https://arxiv.org/abs/2612.26449, Lemma 4 (the factorial cutoff). Lean: https://github.com/Tariolle/brocard-ramanujan/blob/8b32ea8c3760efc3223aad0cb3e71935fa5222fc/lean/BrocardBound.lean#L15 (brocard_bound); reduction https://github.com/Tariolle/brocard-ramanujan/blob/8b32ea8c3760efc3223aad0cb3e71935fa5222fc/lean/Conditional.lean#L8-L10 and https://github.com/Tariolle/brocard-ramanujan/blob/8b32ea8c3760efc3223aad0cb3e71935fa5222fc/lean/LargeReduce.lean#L57-L61; preprint direction: openai/math preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026

import Mathlib.Data.Nat.Factorial.Basic

namespace Brocard

theorem large_solution_bound (n m : ℕ) (h : Nat.factorial n + 1 = m ^ 2) :
    n < 10 ^ 6 := by sorry

end Brocard
