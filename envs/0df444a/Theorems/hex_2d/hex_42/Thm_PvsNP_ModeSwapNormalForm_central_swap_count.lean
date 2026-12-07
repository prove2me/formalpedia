-- Prove2me | Theorems.hex_2d.hex_42.Thm_PvsNP_ModeSwapNormalForm_central_swap_count
-- name    : PvsNP.ModeSwapNormalForm.central_swap_count
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-06T10:36:10.917812+00:00
-- url     : https://prove2.me/theorems/2d423a4f-541a-55e3-b5cc-f99f9c01c314
-- title:
--   Collecting a two-generator word with a central swap factor counts inversions
-- statement:
--   In a monoid, let a, b and c satisfy ba = abc, with c commuting with a and b. Take any finite word in a and b. If it has r occurrences of a, s occurrences of b, and i pairs with a b before an a, its ordered product equals a to the r times b to the s times c to the i. The pair count can be computed by scanning from right to left and adding the number of a symbols already scanned whenever the current symbol is b.
-- source:
--   Ordered collection of two generators with a central commutation factor, used for switched linear cellular kernels.

import Mathlib

set_option autoImplicit false

theorem PvsNP.ModeSwapNormalForm.central_swap_count {R : Type} [Monoid R] (a b correction : R)
    (swap : b*a = a*b*correction) (commute_a : Commute correction a)
    (commute_b : Commute correction b) (word : List Bool) :
    let counts := word.foldr (fun bit (acc : ℕ × ℕ) =>
      if bit then (acc.1+acc.2, acc.2) else (acc.1, acc.2+1)) (0, 0)
    (word.map (fun bit => if bit then b else a)).prod =
      a^(word.count false) * b^(word.count true) * correction^counts.1 := by sorry
