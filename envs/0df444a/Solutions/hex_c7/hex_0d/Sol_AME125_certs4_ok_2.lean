-- Prove2me | solution 2 for AME125.certs4_ok
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:58:09.835011+00:00
-- url     : https://prove2.me/submissions/b35f49c6-76dc-4d2a-acf4-09f891cc966e

module
public import Definitions.hex_e9.hex_03.Def_AME125_Data
public import Definitions.hex_e6.hex_88.Def_AME125_GraphState
public import Definitions.hex_a7.hex_2b.Def_AME125_Certificate
set_option autoImplicit false
@[expose] public section
public section
open AME125
open scoped Matrix
set_option maxRecDepth 50000
theorem solution : certs4.all certOK = true := by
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
