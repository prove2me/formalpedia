-- Prove2me | Theorems.hex_27.hex_99.Thm_OppermannConjecture_lower_of_gt_300
-- name    : OppermannConjecture.lower_of_gt_300
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-14T04:12:49.856084+00:00
-- url     : https://prove2.me/theorems/2799f61a-6832-5136-8108-a8fbb623f2b9
-- title:
--   Oppermann's conjecture - lower interval, n > 300
-- statement:
--   For every natural number $n>300$ there is a prime $p$ satisfying
--   $$
--   n^2-n < p < n^2.
--   $$
--   This is the lower-interval tail of Oppermann's conjecture beyond the range already certified by `LefebvreVariations.oppermann_of_le_300` (which covers $2\le n\le 300$). It is open; it does not address $n\le 300$, which is proved separately.
--
--   **Formalization Note** $n^2-n$ denotes natural-number subtraction, equal to $n(n-1)$ for $n>1$; set membership $p\in Ioo(a,b)$ means $a<p\wedge p<b$.
-- source:
--   L. Oppermann, "Om vor Kundskab om Primtallenes Mængde mellem givne Grændser", Oversigt over det Kongelige Danske Videnskabernes Selskabs Forhandlinger (1882), 169--179; https://en.wikipedia.org/wiki/Oppermann%27s_conjecture. Tail of the lower-interval conjunct of the Prove2Me theorem `OppermannConjecture.oppermann`, beyond the certified range of `LefebvreVariations.oppermann_of_le_300`.

import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Interval.Set.Basic

open Set

namespace OppermannConjecture

theorem lower_of_gt_300 (n : ℕ) (hn : n > 300) :
    ∃ p : ℕ, Nat.Prime p ∧ p ∈ Ioo (n ^ 2 - n) (n ^ 2) := by
  sorry

end OppermannConjecture
