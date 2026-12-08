-- Prove2me | solution 3 for Octonion.mul_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:07:08.805875+00:00
-- url     : https://prove2.me/submissions/adbbc8ac-9133-4149-a2fe-b8fb7d2a96d7

import Definitions.hex_4e.hex_78.Def_CompositionAlgebras_Octonions
import Definitions.hex_60.hex_6f.Def_CompositionAlgebras_OctonionTrace
set_option autoImplicit true
open Octonion
theorem solution (x y : Octonion) : x * y = mul x y := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold mul; first | rfl | simp_all | ring | omega | grind | aesop)
