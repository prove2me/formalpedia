-- Prove2me | solution 2 for Q794N.zero6_ok_q809l
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:58:21.966385+00:00
-- url     : https://prove2.me/submissions/ed244d7e-6dc5-4439-8ace-60438777ae2f

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439
import Definitions.hex_ca.hex_f1.Def_Q809L000
open Q794N
open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
variable {k : State → State}
theorem solution : zero6.all MI.ok = true := by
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
