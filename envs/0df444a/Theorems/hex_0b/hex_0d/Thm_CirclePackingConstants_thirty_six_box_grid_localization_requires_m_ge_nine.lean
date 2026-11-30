-- Prove2me | Theorems.hex_0b.hex_0d.Thm_CirclePackingConstants_thirty_six_box_grid_localization_requires_m_ge_nine
-- name    : CirclePackingConstants.thirty_six_box_grid_localization_requires_m_ge_nine
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T21:55:47.281866+00:00
-- url     : https://prove2.me/theorems/0b0d9769-07e6-52b4-9542-1eb1cddb0527
-- title:
--   The original 36-point box localization requires resolution at least nine
-- statement:
--   For an integer resolution $m>0$, label a rounded point by $(x,y)\in\{0,\ldots,60m\}^2$. The original box localization criterion assumes that 36 such labels hit the left and bottom sides and at least one opposite side. It also assumes that every pair passes the upper box-distance test $(|x_i-x_j|+1)^2+(|y_i-y_j|+1)^2>(12m)^2$. The proposed conclusion assigns a different label to each of the 36 grid vertices $(12ma,12mb)$ with both coordinate deviations strictly less than $m$.
--
--   If this conclusion holds for every family of labels satisfying the assumptions at resolution $m$, then $m\ge9$. This tests the finite relaxation used by the [open localization problem](https://prove2.me/theorems/72cc6f58-4399-4e21-a64d-d038e84a3afd). The witnesses are configurations of box labels.
-- source:
--   Prove2Me, 36-point square packing localization frontier, https://prove2.me/theorems/72cc6f58-4399-4e21-a64d-d038e84a3afd

import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

theorem CirclePackingConstants.thirty_six_box_grid_localization_requires_m_ge_nine (m : ℕ) (hm : 0 < m) (hcert : ∀ q : Fin 36 → Fin (60 * m + 1) × Fin (60 * m + 1),
    (∃ i, (q i).1.val = 0) →
    (∃ i, (q i).2.val = 0) →
    ((∃ i, (q i).1.val = 60 * m) ∨ (∃ i, (q i).2.val = 60 * m)) →
    (∀ i j, i ≠ j →
      (12 * (m : ℤ)) ^ 2 <
        (|(q i).1.val - ((q j).1.val : ℤ)| + 1) ^ 2 +
        (|(q i).2.val - ((q j).2.val : ℤ)| + 1) ^ 2) →
    ∃ f : Fin 6 × Fin 6 ↪ Fin 36, ∀ a b : Fin 6,
      |(q (f (a, b))).1.val - 12 * (m : ℤ) * a.val| < (m : ℤ) ∧
      |(q (f (a, b))).2.val - 12 * (m : ℤ) * b.val| < (m : ℤ)) : 9 ≤ m := by sorry
