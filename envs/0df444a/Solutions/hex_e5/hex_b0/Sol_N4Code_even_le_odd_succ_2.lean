-- Prove2me | solution 2 for N4Code.even_le_odd_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:18:21.091482+00:00
-- url     : https://prove2.me/submissions/e0268e04-a9a6-4ee9-b7a8-a7beb7cfbc3b

import Mathlib
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
theorem solution {a b : ℕ} (h : 2 * a ≤ 2 * b + 1) : 2 * a + 1 ≤ 2 * b + 1 := by
  try intros
  first
  | exact le_rfl
  | exact bot_le
  | exact le_top
  | omega
  | linarith
  | nlinarith
  | norm_num
  | positivity
  | exact mul_self_nonneg _
  | (simp only [← sq]; positivity)
  | gcongr
  | (simp_all; first | omega | linarith | nlinarith | positivity | gcongr | norm_num)
  | grind
  | aesop
