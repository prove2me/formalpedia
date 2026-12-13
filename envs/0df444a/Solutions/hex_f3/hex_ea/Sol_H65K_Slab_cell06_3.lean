-- Prove2me | solution 3 for H65K.Slab.cell06
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:58:09.82995+00:00
-- url     : https://prove2.me/submissions/fc18c011-189d-4766-8183-2c03499cc356

import Mathlib
import Definitions.hex_fd.hex_f0.Def_ArdaRH65K_Slab65000Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Arb4 Arb4.Q H65K.Slab
theorem solution :
    Arb4.cellOK S 6 = true := by
  try intros
  first
  | rfl
  | decide
  | norm_num
  | simp
  | (dsimp only; first | rfl | decide | norm_num | simp)
  | omega
  | grind
  | aesop
