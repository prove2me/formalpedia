-- Prove2me | solution 2 for N4Code.n_eq_3k
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T17:24:09.342696+00:00
-- url     : https://prove2.me/submissions/541519b5-2513-459c-b26f-ca65a217ce06

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
theorem solution {n : ℕ} (h : n % 3 = 0) (hn1 : 1 ≤ n) :
    n = n / 3 + 1 + n / 3 + (n / 3 - 1) := by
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
  | gcongr
  | (simp_all; first | omega | linarith | nlinarith | positivity | gcongr | norm_num)
  | grind
  | aesop
