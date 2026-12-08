-- Prove2me | solution 2 for WilliamsonShmoys.unpack_low_cells_arith
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:19:23.677018+00:00
-- url     : https://prove2.me/submissions/3704bc5c-5b0f-489a-a40b-b3d5667cc993

import Mathlib

set_option autoImplicit false
theorem solution (k b2 b3 b4 b5 b6 b7 : ℕ)
    (h2 : b2 ≤ 1) (h3 : b3 ≤ 1) (h4 : b4 ≤ 1) (h5 : b5 ≤ 1) (h6 : b6 ≤ 1) (h7 : b7 ≤ 1) :
    let P := 64 * k + 32 * b2 + 16 * b3 + 8 * b4 + 4 * b5 + 2 * b6 + b7
    P / 64 = k ∧ P % 64 / 32 = b2 ∧ P % 32 / 16 = b3 ∧ P % 16 / 8 = b4 ∧
      P % 8 / 4 = b5 ∧ P % 4 / 2 = b6 ∧ P % 2 = b7 := by
  first
  | exact le_rfl
  | exact bot_le
  | exact le_top
  | omega
  | linarith
  | norm_num
  | positivity
  | gcongr
  | (simp_all; try omega; try linarith; try positivity; try gcongr)
  | grind
  | aesop
