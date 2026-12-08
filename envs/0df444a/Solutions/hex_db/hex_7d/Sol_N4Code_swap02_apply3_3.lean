-- Prove2me | solution 3 for N4Code.swap02_apply3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:14:24.321631+00:00
-- url     : https://prove2.me/submissions/e785b052-fc37-495b-a0fd-86c9be61a323

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
theorem solution : swap02 3 = (3 : Fin 4) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
