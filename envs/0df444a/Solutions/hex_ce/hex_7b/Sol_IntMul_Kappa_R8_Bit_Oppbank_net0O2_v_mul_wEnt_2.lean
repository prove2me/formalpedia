-- Prove2me | solution 2 for IntMul.Kappa.R8.Bit.Oppbank.net0O2_v_mul_wEnt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:55:32.336655+00:00
-- url     : https://prove2.me/submissions/9914d219-e0a9-4b3a-8538-dc191b39d194

import Definitions.hex_f4.hex_0c.Def_IntMul_Kappa_R8_Data_BitOppbankConsts
import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
open IntMul.Kappa.R8.Bit.Oppbank
open IntMul.Kappa.R8.Bit.Oppbank
set_option maxHeartbeats 120000
theorem solution : v * wEnt = 6272882 := by
  try intros
  first | rfl | trivial | assumption | omega | ring | abel | norm_num | positivity | exact mul_self_nonneg _ | linarith | exact le_rfl | exact bot_le | decide | simp | simp_all
