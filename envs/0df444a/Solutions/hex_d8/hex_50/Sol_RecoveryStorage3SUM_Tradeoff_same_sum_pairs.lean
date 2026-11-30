-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.same_sum_pairs
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:58:23.522888+00:00
-- url     : https://prove2.me/submissions/a79395f7-daa8-47a5-b5f2-4c5d671f734b

import Mathlib
set_option autoImplicit false
theorem solution (P : Finset (ℤ × ℤ)) (s : ℤ) :
    ((P ×ˢ P).filter (fun x => x.1.1 + x.1.2 = s ∧ x.2.1 + x.2.2 = s)).card =
      (P.filter (fun x => x.1 + x.2 = s)).card ^ 2 := by
  rw [Finset.filter_product (p := fun x : ℤ × ℤ => x.1 + x.2 = s)
    (q := fun x : ℤ × ℤ => x.1 + x.2 = s), Finset.card_product, sq]
