-- Prove2me | Theorems.hex_03.hex_b8.Thm_LL_NormMainGrid1201_norm_main_part_grid_ge_pos_3
-- name    : LL_NormMainGrid1201.norm_main_part_grid_ge_pos_3
-- status  : Proved
-- author  : @sthubbar
-- created : 2026-12-01T05:54:56.972293+00:00
-- url     : https://prove2.me/theorems/03b8afe9-dd58-5196-9acd-aa04212a5d38
-- title:
--   $|M(u)| \ge 11/10$ at $u = 1+3/20 + \tfrac32 i$
-- statement:
--   Let $u = 1 + 3/20 + \tfrac32 i$. Then $\left| (u-1)\sum_{n=1}^{10} \frac{1}{n^{u}} + 10^{1-u} \right| \ge \frac{11}{10}$, where complex powers use the principal branch.
-- source:
--   Lab decomposition of the zeta bounds in H. A. Helfgott, The ternary Goldbach problem, arXiv:1305.2897v4, https://arxiv.org/abs/1305.2897

import Mathlib

open Real Complex

namespace LL_NormMainGrid1201
theorem norm_main_part_grid_ge_pos_3 :
    11 / 10 ≤ ‖((1 + ((3 : ℕ) : ℝ) / 20 : ℝ) + ((3 / 2 : ℝ) : ℂ) * I - 1) *
        (∑ n ∈ Finset.Icc (1 : ℕ) 10,
          1 / (n : ℂ) ^ (((1 + ((3 : ℕ) : ℝ) / 20 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I)) +
      (10 : ℂ) ^ (1 - (((1 + ((3 : ℕ) : ℝ) / 20 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I))‖ := by sorry
end LL_NormMainGrid1201
