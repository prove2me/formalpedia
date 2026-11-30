-- Prove2me | Theorems.hex_3d.hex_77.Thm_LL_VinoMonotone1128_leaf_count_add_n_le
-- name    : LL_VinoMonotone1128.leaf_count_add_n_le
-- status  : Proved
-- author  : @sthubbar
-- created : 2026-11-28T12:32:46.826797+00:00
-- url     : https://prove2.me/theorems/3d77e75f-2533-5830-aa3c-9ea4be6effb1
-- title:
--   $J_{b+n}(P)\le P^{2n}J_b(P)$ for the number of solutions of Vinogradov's system
-- statement:
--   For all natural numbers $n,b,P$, let $J_{c}(P)$ be the number of pairs $(x,y)\in\{1,\dots,P\}^{c}\times\{1,\dots,P\}^{c}$ with $\sum_{i}x_i^{j}=\sum_{i}y_i^{j}$ for every $1\le j\le n$. Then $J_{b+n}(P)\le P^{2n}\,J_{b}(P)$, as real numbers.
-- source:
--   A. A. Karatsuba, Trudy Mat. Inst. Steklov 112, 1971, page 243, Lemma 1, the monotonicity step of Vinogradov's mean value theorem.

import Mathlib

open Classical

namespace LL_VinoMonotone1128
theorem leaf_count_add_n_le :
    ∀ n b P : ℕ,
      ∑ x : Fin (b + n) → Fin P, ∑ y : Fin (b + n) → Fin P,
        (if (∀ j : Fin n,
            ∑ i : Fin (b + n), (((x i).val + 1 : ℕ) : ℝ) ^ ((j : ℕ) + 1)
              = ∑ i : Fin (b + n), (((y i).val + 1 : ℕ) : ℝ) ^ ((j : ℕ) + 1))
          then (1 : ℝ) else 0)
      ≤ (P : ℝ) ^ (2 * n) *
        ∑ x : Fin b → Fin P, ∑ y : Fin b → Fin P,
          (if (∀ j : Fin n,
              ∑ i : Fin b, (((x i).val + 1 : ℕ) : ℝ) ^ ((j : ℕ) + 1)
                = ∑ i : Fin b, (((y i).val + 1 : ℕ) : ℝ) ^ ((j : ℕ) + 1))
            then (1 : ℝ) else 0) := by sorry
end LL_VinoMonotone1128
